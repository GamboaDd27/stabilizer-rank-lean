module

public import RankTransfer.Distill.Orientation

/-!
Eight-copy concentration following Rizzo and Leone, Appendix B.2.
The first wire labels complementary words and the last enforces parity.
Fixing the positive X syndrome coherently removes the first wire.
The remaining six wires are two three-bit registers.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace RankTransfer.Qubits.Concentrate
open Pauli Distill Complex Concentration

abbrev Triple := Bits 3
abbrev Pair := Triple × Triple
abbrev Octet := Bits 8

/-- The product instance also covers additional spectator registers. -/
abbrev instPair : Ports Pair := inferInstance

def hadScale : ℂ := ↑(Real.sqrt 2) / 2

theorem hadScale_cube : hadScale^3 = (↑(Real.sqrt 8) : ℂ)⁻¹ := by
  have hs : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2^2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [hs, ofReal_mul, ofReal_ofNat]
  apply eq_inv_of_mul_eq_one_left
  unfold hadScale
  ring_nf
  rw [show (Real.sqrt 2 : ℂ)^4 = ((Real.sqrt 2 : ℂ)^2)^2 by ring, sqrt2sq]
  norm_num

def parity (y : Triple) := y 0 ^^ y 1 ^^ y 2

def word (p t : Bool) (u : Pair) : Octet :=
  ![t, t ^^ u.1 0, t ^^ u.1 1, t ^^ u.1 2, t ^^ u.2 0, t ^^ u.2 1,
    t ^^ u.2 2, t ^^ p ^^ parity u.1 ^^ parity u.2]

private def parse (x : Octet) : Bool × Bool × Pair :=
  let t := x 0
  let i : Triple := ![t ^^ x 1, t ^^ x 2, t ^^ x 3]
  let j : Triple := ![t ^^ x 4, t ^^ x 5, t ^^ x 6]
  (t ^^ x 7 ^^ parity i ^^ parity j, t, i, j)

theorem triple_cases (z : Triple) : ∃ a b c, z = ![a,b,c] :=
  ⟨_,_,_,(Code.triple z).symm⟩

theorem pair_cases (u : Pair) :
    ∃ a b c d e f : Bool, u = (![a,b,c], ![d,e,f]) := by
  exact ⟨_,_,_,_,_,_, Prod.ext (Distill.Code.triple u.1).symm (Distill.Code.triple u.2).symm⟩

theorem word_bij : Function.Bijective (fun p : Bool × Bool × Pair => word p.1 p.2.1 p.2.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨Function.LeftInverse.injective (g := parse) ?_, by simp [Octet, Pair, Triple, Bits, Words]⟩
  rintro ⟨p,t,u⟩
  obtain ⟨a,b,c,d,e,f,rfl⟩ := pair_cases u
  change parse (word p t _) = _
  simp [parse, word, parity, Bool.xor_left_comm, Bool.xor_comm]

theorem word_eq (p q t s : Bool) (u v : Pair) :
    word p t u = word q s v ↔ p = q ∧ t = s ∧ u = v := by
  simpa only [Prod.mk.injEq] using word_bij.1.eq_iff (a := (p,t,u)) (b := (q,s,v))

theorem parity_wire {n} {a : Bits n → Triple} (h : wired a) :
    Wire n (fun w => parity (a w)) := (Wire.xor (h 0) (h 1)).xor (h 2)

theorem word_wire {n} (p : Bool) {t : Bits n → Bool} (ht : Wire n t) {u : Bits n → Pair} (h : wired u) :
    wired (fun w => word p (t w) (u w)) := by
  intro i
  refine Fin.cases ht (fun i => ?_) i
  refine Fin.cases (ht.xor (h.1 0)) (fun i => ?_) i
  refine Fin.cases (ht.xor (h.1 1)) (fun i => ?_) i
  refine Fin.cases (ht.xor (h.1 2)) (fun i => ?_) i
  refine Fin.cases (ht.xor (h.2 0)) (fun i => ?_) i
  refine Fin.cases (ht.xor (h.2 1)) (fun i => ?_) i
  refine Fin.cases (ht.xor (h.2 2)) (fun i => ?_) i
  exact Fin.cases (((ht.xor (.const p)).xor (parity_wire h.1)).xor (parity_wire h.2))
    (fun j => Fin.elim0 j) i

/-- Projection onto the positive X syndrome and fixed Z parity, followed by
identifying each complementary pair with its six-bit label. -/
def project (p : Bool) (u : Pair) (x : Octet) :=
  ∑ t, h2 false t * (if x = word p t u then 1 else 0)

theorem project_free (p : Bool) : Free (project p) := by
  intro n u x hu hx
  unfold project
  apply Ports.sum
  intro m q t ht
  have ht' := Ports.rename hu q
  apply Factor.mul (h2_free (Wire.const _) ht)
  apply bitEq (Ports.rename hx q)
  exact word_wire p ht ht'

theorem project_entry (p q t : Bool) (u v : Pair) :
    project p u (word q t v) = if q = p ∧ v = u then (Real.sqrt 2 : ℂ)/2 else 0 := by
  by_cases e : q = p <;> by_cases h : v = u <;> simp [project, word_eq, h2, signBit, e, h]

def effect {A B : Type} [Fintype B] (K : B → A → ℂ) (i j : A) :=
  ∑ b, conj (K b i) * K b j

theorem project_gram (p q r t s : Bool) (u v : Pair) :
    effect (project p) (word q t u) (word r s v) =
      if q = p ∧ r = p ∧ u = v then 1/2 else 0 := by
  by_cases h : q = p <;> by_cases k : r = p <;> by_cases e : u = v <;>
    simp [effect, project_entry, h, k, e, apply_ite (conj : ℂ → ℂ), map_ofNat]
  ring_nf
  norm_num [sqrt2sq]

end RankTransfer.Qubits.Concentrate
