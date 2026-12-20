module

public import RankTransfer.CCZ.Syndrome

/-!
A branch matrix for Gidney–Fowler catalysis. One T and one CCZ
give three T states. Apply H S H to the last CCZ wire, change the
first two bits by that wire, and measure the catalyst XOR the
three-bit parity. The outcome controls a Clifford phase correction.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace RankTransfer.Qubits.Catalysis
open Pauli Distill Complex Concentration

open Concentrate (Triple parity parity_wire triple_cases)

abbrev Four := Bool × Triple

def sPhase (b : Bool) : ℂ := if b then I else 1

/-- H S H in computational coordinates. -/
def mix (b a : Bool) : ℂ :=
  (1+I)/2 * sPhase (b ^^ a) * signBit true (b ^^ a)

theorem mix_tp : IsTP (fun _ : Unit => mix) := by
  intro i j
  cases i <;> cases j <;> simp [gram, mix, sPhase, signBit, map_ofNat] <;>
    ring_nf <;> norm_num [I_sq]

def relabel (s : Four) : Four :=
  (s.1 ^^ parity s.2, ![s.2 0 ^^ s.2 2, s.2 1 ^^ s.2 2, s.2 2])

theorem relabel_twice : Function.Involutive relabel := by
  rintro ⟨t,b⟩
  obtain ⟨a,b,c,rfl⟩ := triple_cases b
  revert t a b c
  decide

def phaseFix (t : Bool) (b : Triple) :=
  sPhase (b 2) * if t then sPhase (parity b) else 1

def raw (s i : Four) :=
  id2 s.1 i.1 * id2 (s.2 0) (i.2 0) * id2 (s.2 1) (i.2 1) * mix (s.2 2) (i.2 2)

def step (t : Bool) (b : Triple) (i : Four) := phaseFix t b * raw (relabel (t,b)) i

theorem step_free (t : Bool) : Free (step t) := by
  intro n b i hb hi
  have hh : Factor (fun w => phaseFix t (b w)) := by
    cases t
    · exact (Wire.s (hb 2)).mul (.const 1)
    · exact (Wire.s (hb 2)).mul (Wire.s (parity_wire hb))
  have hw := Wire.xor (hb 2) (hi.2 2)
  exact hh.mul ((((Wire.delta ((Wire.const t).xor (parity_wire hb)) hi.1).mul
    (Wire.delta ((hb 0).xor (hb 2)) (hi.2 0))).mul
    (Wire.delta ((hb 1).xor (hb 2)) (hi.2 1))).mul
    (((Factor.const _).mul (Wire.s hw)).mul (Wire.sign (Wire.const true) hw)))

private theorem raw_tp (i j : Four) :
    (∑ s, conj (raw s i) * raw s j) = if i = j then 1 else 0 := by
  have e : i = j ↔ i.1 = j.1 ∧ i.2 0 = j.2 0 ∧ i.2 1 = j.2 1 ∧ i.2 2 = j.2 2 := by
    refine ⟨by rintro rfl; simp, fun ⟨h,h₀,h₁,h₂⟩ => Prod.ext h ?_⟩
    rw [← Code.triple i.2, ← Code.triple j.2, h₀, h₁, h₂]
  have hm := mix_tp (i.2 2) (j.2 2)
  rw [gram, Fintype.sum_unique] at hm
  have hd (x y : Bool) : (∑ z, conj (id2 z x) * id2 z y) = if x = y then 1 else 0 := by
    simpa only [gram, Fintype.sum_unique] using id2_tp x y
  simp only [Fintype.sum_prod_type, Code.triples]
  calc
    _ = (∑ a, conj (id2 a i.1) * id2 a j.1) *
        ((∑ b, conj (id2 b (i.2 0)) * id2 b (j.2 0)) *
        ((∑ c, conj (id2 c (i.2 1)) * id2 c (j.2 1)) *
         (∑ z, conj (mix z (i.2 2)) * mix z (j.2 2)))) := by
      simp only [Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun z _ => ?_
      simp [raw]; ring
    _ = _ := by rw [hd, hd, hd, hm]; simp only [e, ite_and]; split_ifs <;> simp

theorem step_tp : IsTP step := by
  have u (b : Bool) : conj (sPhase b) * sPhase b = 1 := by cases b <;> simp [sPhase]
  have f (t : Bool) (b : Triple) : conj (phaseFix t b) * phaseFix t b = 1 := by
    cases t
    · simpa [phaseFix] using u (b 2)
    · simp only [phaseFix, ite_true, map_mul]
      rw [mul_mul_mul_comm, u, u, one_mul]
  intro i j
  let e := relabel_twice.toPerm
  rw [gram, ← Fintype.sum_prod_type']
  refine Eq.trans ?_ ((Equiv.sum_comp e (fun s => conj (raw s i) * raw s j)).trans (raw_tp i j))
  refine Finset.sum_congr rfl fun s _ => ?_
  change conj (phaseFix s.1 s.2 * raw (relabel s) i) * (phaseFix s.1 s.2 * raw (relabel s) j) = _
  rw [map_mul, mul_mul_mul_comm, f, one_mul]
  rfl

end RankTransfer.Qubits.Catalysis
