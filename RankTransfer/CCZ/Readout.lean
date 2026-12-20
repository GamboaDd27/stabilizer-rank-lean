module

public import RankTransfer.CCZ.Syndrome

/-!
Measure the first triple in the X basis. Keep the odd-weight
outcomes. On the other triple, extract the parity and apply H
to the final two wires. The all-ones outcome needs a phase correction.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace RankTransfer.Qubits.Concentrate
open Pauli Distill Complex Concentration

def observe (r v : Triple) (u : Pair) :=
  Code.walsh r u.1 * if u.2 = v then (1 : ℂ) else 0

theorem observe_tp : IsTP observe := by
  rintro ⟨u,v⟩ ⟨u',v'⟩
  by_cases h : v = v' <;>
    simp [gram, observe, h, apply_ite (conj : ℂ → ℂ), Code.orth]

theorem observe_free (r : Triple) : Free (observe r) := by
  intro n b a hb ha
  exact (Factor.prod _ (fun i => h2_free (Wire.const (r i)) (ha.1 i))).mul (bitEq ha.2 hb)

def allOnes (r : Triple) := r 0 && r 1 && r 2

def adjust (r : Triple) (i : Bool) : ℂ :=
  if allOnes r then -1 * signBit true i else 1

def decode (r b z : Triple) :=
  adjust r (b 0) * id2 (b 0) (parity z) * h2 (b 1) (z 1) * h2 (b 2) (z 2)

theorem decode_free (r : Triple) : Free (decode r) := by
  intro n b z hb hz
  have h : Factor (fun w => adjust r (b w 0)) := by
    unfold adjust
    cases allOnes r
    · exact .const 1
    · exact (Factor.const (-1)).mul (Wire.sign (Wire.const true) (hb 0))
  exact ((h.mul (id2_free (hb 0) (parity_wire hz))).mul
    (h2_free (hb 1) (hz 1))).mul (h2_free (hb 2) (hz 2))

theorem decode_tp (r : Triple) : IsTP (fun _ : Unit => decode r) := by
  intro i j
  have h (a : Bool) : conj (adjust r a) * adjust r a = 1 := by
    cases a <;> simp [adjust, signBit]
    split <;> simp
  have e : i = j ↔ parity i = parity j ∧ i 1 = j 1 ∧ i 2 = j 2 := by
    refine ⟨by rintro rfl; simp, fun ⟨hp,h1,h2⟩ => ?_⟩
    simp [parity, h1, h2] at hp
    rw [← Code.triple i, ← Code.triple j, hp, h1, h2]
  have ortho (a b : Bool) :
      (∑ k, conj (h2 k a) * h2 k b) = if a = b then 1 else 0 := by
    simpa only [gram, Fintype.sum_unique] using h2_tp a b
  rw [gram, Fintype.sum_unique, Code.triples]
  calc
    _ = ∑ x, (conj (id2 x (parity i)) * id2 x (parity j)) *
        ((∑ y, conj (h2 y (i 1)) * h2 y (j 1)) *
         (∑ z, conj (h2 z (i 2)) * h2 z (j 2))) := by
      simp only [Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z _ => ?_
      simp [decode]
      linear_combination (conj (id2 x (parity i)) * id2 x (parity j) *
        conj (h2 y (i 1)) * h2 y (j 1) * conj (h2 z (i 2)) * h2 z (j 2)) * h x
    _ = _ := by
      simp only [ortho]
      simp [id2, apply_ite (conj : ℂ → ℂ), e, ite_and]
      split_ifs <;> first | rfl | grind

abbrev secondStage : Trial Pair Triple where
  Y := Triple
  M r := mm (decode r) (observe r)
  ok := parity
  free r := (decode_free r).mm (observe_free r)
  tp i j := by
    have h := mm_tp observe_tp decode_tp i j
    rw [gram, Fintype.sum_prod_type] at h
    simp only [Fintype.sum_unique] at h
    exact h

end RankTransfer.Qubits.Concentrate
