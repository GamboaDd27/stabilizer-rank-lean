module

public import RankTransfer.Slicing

/-!
The two-row recursion bounds the support and phases. The resulting
finite set of amplitude patterns need not consist entirely of rays.
Only its finiteness is needed to attain the best overlap.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits.Clifford
open Pauli Complex
variable {n : ℕ} {a b : Q n} {c : ℂ}

def Shape (c : ℂ) (v : Q n) : Prop :=
  ∀ w, v w = 0 ∨ ∃ r, Fourth r ∧ v w = c * r

theorem Orbit.shape (p : Orbit a b) (h : Shape c a) : Shape c b := by
  induction p with
  | refl => exact h
  | x i _ ih => exact fun w => ih (toggleAt i w)
  | @z v i _ ih =>
    intro w
    change signBit true (w i) * v w = 0 ∨ ∃ r, Fourth r ∧ signBit true (w i) * v w = c*r
    cases e : w i
    · simpa [signBit] using ih w
    · rcases ih w with h₀ | ⟨r,hr,he⟩
      · left; rw [h₀, mul_zero]
      · exact Or.inr ⟨-r, hr.neg, by simp [signBit, he]⟩
  | @phaseI v _ ih =>
    intro w
    rw [PiLp.smul_apply, smul_eq_mul]
    rcases ih w with h₀ | ⟨r,hr,he⟩
    · left; rw [h₀, mul_zero]
    · exact Or.inr ⟨I*r, hr.times, by rw [he]; ring⟩

theorem Orbit.card (p : Orbit a b) : (supp b).card = (supp a).card := by
  induction p with
  | refl => rfl
  | @x v i _ ih =>
    refine Eq.trans ?_ ih
    rw [supp, supp, Finset.card_filter, Finset.card_filter]
    exact Equiv.sum_comp (toggle_twice i).toPerm (fun w => if v w ≠ 0 then (1 : ℕ) else 0)
  | @z v i _ ih =>
    have he : supp (Z i v) = supp v := by
      ext w
      cases h : w i <;> simp [Z, signBit, h]
    rw [he, ih]
  | @phaseI v _ ih =>
    have he : supp (I • v) = supp v := by ext w; simp [I_ne_zero]
    rw [he, ih]

theorem ray_shape (h : Ray n a) : ∃ c, Shape c a := by
  induction n with
  | zero =>
    refine ⟨a (zeroWord 0), fun w => Or.inr ⟨1, Or.inl rfl, ?_⟩⟩
    rw [Subsingleton.elim w (zeroWord 0), mul_one]
  | succ n ih =>
    have both : ∃ c, Shape c (row a false) ∧ Shape c (row a true) := by
      have hl := linked_rows h
      generalize row a false = r, row a true = s at hl ⊢
      cases hl with
      | left h =>
        obtain ⟨c,hc⟩ := ih h
        exact ⟨c,hc,fun _ => Or.inl rfl⟩
      | right h =>
        obtain ⟨c,hc⟩ := ih h
        exact ⟨c,fun _ => Or.inl rfl,hc⟩
      | both h p =>
        obtain ⟨c,hc⟩ := ih h
        exact ⟨c,hc,p.shape hc⟩
    obtain ⟨c,h₀,h₁⟩ := both
    refine ⟨c, fun w => ?_⟩
    rw [← Fin.cons_self_tail w]
    cases w 0
    · exact h₀ _
    · exact h₁ _

theorem ray_flat (h : Ray n a) (i j : Bits n) (hi : a i ≠ 0) (hj : a j ≠ 0) :
    ‖a i‖ = ‖a j‖ := by
  obtain ⟨c,hc⟩ := ray_shape h
  have ht (w : Bits n) (hw : a w ≠ 0) : ‖a w‖ = ‖c‖ := by
    obtain ⟨r,hr,he⟩ := (hc w).resolve_left hw
    rw [he, norm_mul]
    rcases hr with rfl | rfl | rfl | rfl <;> simp
  exact (ht i hi).trans (ht j hj).symm

theorem card_rows (v : Q (n+1)) :
    (supp v).card = (supp (row v false)).card + (supp (row v true)).card := by
  simp only [supp, Finset.card_filter]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool))
    (fun w => if v w ≠ 0 then (1 : ℕ) else 0), Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

private theorem power_or_zero (h : Ray n a) :
    (supp a).card = 0 ∨ ∃ d : ℕ, (supp a).card = 2^d := by
  induction n with
  | zero =>
    have ht : (supp a).card ≤ 1 := (Finset.card_le_univ _).trans (by simp [Bits, Words])
    by_cases h₀ : (supp a).card = 0
    · exact .inl h₀
    · exact .inr ⟨0, by omega⟩
  | succ n ih =>
    rw [card_rows]
    have hz : (supp (0 : Q n)).card = 0 := by simp [supp]
    have hl := linked_rows h
    generalize row a false = r, row a true = s at hl ⊢
    cases hl with
    | left h => rw [hz, add_zero]; exact ih h
    | right h => rw [hz, zero_add]; exact ih h
    | both h p =>
      rw [p.card]
      rcases ih h with he | ⟨d,he⟩
      · exact .inl (by rw [he, add_zero])
      · exact .inr ⟨d+1, by rw [he, pow_succ, mul_two]⟩

theorem ray_size (h : Ray n a) (ha : a ≠ 0) : ∃ d : ℕ, (supp a).card = 2^d := by
  refine (power_or_zero h).resolve_left ?_
  intro hz
  apply ha
  apply PiLp.ext
  intro w
  by_contra hw
  exact Finset.card_ne_zero_of_mem ((mem_supp a w).mpr hw) hz

def alphabet : Finset ℂ := {0, 1, -1, I, -I}

def pattern (r : Bits n → ↥alphabet) : Q n := WithLp.toLp 2 fun w => (r w).val

theorem finite_patterns (h : Ray n a) :
    ∃ (r : Bits n → ↥alphabet) (c : ℂ), a = c • pattern r := by
  obtain ⟨c,hc⟩ := ray_shape h
  have hp (w : Bits n) : ∃ r : ↥alphabet, a w = c * r.val := by
    rcases hc w with hz | ⟨r,hr,he⟩
    · exact ⟨⟨0,by simp [alphabet]⟩, by simp [hz]⟩
    · exact ⟨⟨r,by rcases hr with rfl | rfl | rfl | rfl <;> simp [alphabet]⟩, he⟩
  choose r hr using hp
  exact ⟨r,c,PiLp.ext hr⟩

end RankTransfer.Qubits.Clifford
