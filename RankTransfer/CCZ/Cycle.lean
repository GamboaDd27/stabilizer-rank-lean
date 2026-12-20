module

public import RankTransfer.CCZ.Projectors

/-!
The Clifford SH cycles the three Paulis. Its eighth tensor power
permutes the three nontrivial syndromes of X⊗8 and Z⊗8.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace RankTransfer.Qubits.Concentrate
open Pauli Distill Complex Concentration

def turn (b a : Bool) : ℂ := (if b then I else 1) * h2 b a

theorem rotate_free : Free (eight turn) := by
  intro n b a hb ha
  exact Factor.prod _ fun i => (Wire.s (hb i)).mul (h2_free (hb i) (ha i))

def pullback {A : Type} [Fintype A] (M P : A → A → ℂ) (i j : A) :=
  ∑ a, ∑ b, conj (M a i) * M b j * P a b

private theorem effect_mm (K : Pair → Octet → ℂ) (M : Octet → Octet → ℂ) (i j : Octet) :
    effect (mm K M) i j = pullback M (effect K) i j := by
  simp only [effect, mm, pullback, map_sum, map_mul, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

private theorem pull_eight (P : Local) (i j : Octet) :
    pullback (eight turn) (eight P) i j = eight (pullback turn P) i j := by
  simp only [pullback, eight, map_prod, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum (fun k a => ∑ b, conj (turn a (i k)) * turn b (j k) * P a b)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.prod_sum (fun k b => conj (turn (a k) (i k)) * turn b (j k) * P (a k) b)]

private theorem cyclic :
    pullback turn id2 = id2 ∧ pullback turn px = py ∧
    pullback turn py = pz ∧ pullback turn pz = px := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i j <;> cases i <;> cases j <;>
    simp [pullback, turn, px, py, pz, id2, h2, signBit, map_ofNat] <;>
    ring_nf <;> norm_num [I_sq, sqrt2sq] <;> ring

private theorem rotate_effect (K : Pair → Octet → ℂ) (X Y Z : Local)
    (h : ∀ i j, effect K i j =
      (eight id2 i j + eight X i j - (eight Y i j + eight Z i j)) / 4) (i j : Octet) :
    effect (mm K (eight turn)) i j =
      (eight id2 i j + eight (pullback turn X) i j -
        (eight (pullback turn Y) i j + eight (pullback turn Z) i j)) / 4 := by
  rw [effect_mm, ← cyclic.1, ← pull_eight, ← pull_eight, ← pull_eight, ← pull_eight]
  simp only [pullback, h, ← mul_div_assoc, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_div]

/-- The four branches exhaust the input. The (false, false) outcome
is rejected. The other three use a common decoder in rotated bases. -/
def firstMap : Bool × Bool → Pair → Octet → ℂ
  | (false,false) => project false
  | (false,true) => project true
  | (true,false) => mm (project true) (eight turn)
  | (true,true) => mm (mm (project true) (eight turn)) (eight turn)

theorem first_tp : IsTP firstMap := by
  have h (i j) : effect (project true) i j =
      (eight id2 i j + eight px i j - (eight py i j + eight pz i j)) / 4 := by
    rw [projector]; simp [signBit]; ring
  have k := rotate_effect _ _ _ _ h
  rw [cyclic.2.1, cyclic.2.2.1, cyclic.2.2.2] at k
  have l := rotate_effect _ _ _ _ k
  rw [cyclic.2.1, cyclic.2.2.1, cyclic.2.2.2] at l
  intro i j
  change (∑ y, effect (firstMap y) i j) = _
  rw [Fintype.sum_prod_type, ← eight_id]
  simp only [Fintype.sum_bool, firstMap, k, l, h, projector false, signBit, Bool.false_eq_true,
    Bool.and_false, ite_false]
  ring

abbrev firstStage : Trial Octet Pair where
  Y := Bool × Bool
  M := firstMap
  ok y := y.1 || y.2
  tp := first_tp
  free := by
    rintro ⟨_ | _, _ | _⟩
    · exact project_free _
    · exact project_free _
    · exact (project_free _).mm rotate_free
    · exact ((project_free _).mm rotate_free).mm rotate_free

end RankTransfer.Qubits.Concentrate
