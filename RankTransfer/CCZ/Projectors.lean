module

public import RankTransfer.CCZ.Syndrome

/-!
Compute the two projector matrices used for the syndrome measurement.
The eighth tensor power removes the scalar i in Y = i X Z.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace RankTransfer.Qubits.Concentrate
open Pauli Distill Complex Concentration

abbrev Local := Bool → Bool → ℂ

def px (i j : Bool) : ℂ := if i = !j then 1 else 0
def pz (i j : Bool) := id2 i j * signBit true j
def py (i j : Bool) := I * px i j * signBit true j
def eight (M : Local) (i j : Octet) := ∏ k, M (i k) (j k)

theorem eight_id (i j : Octet) : eight id2 i j = if i = j then 1 else 0 := by
  unfold eight id2
  rw [Fintype.prod_boole]
  by_cases h : i = j
  · subst j; simp
  · rw [ite_eq_right (mt funext h), ite_eq_right h]

private theorem flip (r s : Bool) (v : Pair) :
    (fun k => !(word r s v k)) = word r (!s) v := by
  funext k
  have h : ∀ a b c d e f g t : Bool, ∀ l : Fin 8,
      (!(word a t (![b,c,d],![e,f,g]) l)) =
        word a (!t) (![b,c,d],![e,f,g]) l := by decide
  obtain ⟨a,b,c,d,e,f,rfl⟩ := pair_cases v
  exact h _ _ _ _ _ _ _ _ _

private theorem word_sign (r s : Bool) (v : Pair) :
    (∏ k, signBit true (word r s v k)) = signBit true r := by
  have e (x y : Bool) : signBit true x * signBit true y = signBit true (x ^^ y) := by
    cases x <;> cases y <;> simp [signBit]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, e]
  congr 1
  obtain ⟨a,b,c,d,e,f,rfl⟩ := pair_cases v
  revert r s a b c d e f
  decide

private theorem eight_x (i : Octet) (r s : Bool) (v : Pair) :
    eight px i (word r s v) = if i = word r (!s) v then 1 else 0 := by
  change eight id2 i (fun k => !(word r s v k)) = _
  rw [eight_id, flip]

private theorem eight_z (i : Octet) (r s : Bool) (v : Pair) :
    eight pz i (word r s v) = eight id2 i (word r s v) * signBit true r := by
  simp only [eight, pz, Finset.prod_mul_distrib, word_sign]

private theorem eight_y (i : Octet) (r s : Bool) (v : Pair) :
    eight py i (word r s v) = eight px i (word r s v) * signBit true r := by
  have h : I^8 = 1 := by rw [show (8:ℕ) = 2*4 by decide, pow_mul, I_sq]; norm_num
  simp [eight, py, Finset.prod_mul_distrib, word_sign, h]

theorem projector (p : Bool) (i j : Octet) :
    effect (project p) i j = (eight id2 i j + eight px i j +
      signBit true p * (eight pz i j + eight py i j)) / 4 := by
  obtain ⟨⟨q,t,u⟩,rfl⟩ := word_bij.2 i
  obtain ⟨⟨r,s,v⟩,rfl⟩ := word_bij.2 j
  rw [project_gram, eight_z, eight_y, eight_x, eight_id]
  simp only [word_eq]
  by_cases h : u = v
  · cases p <;> cases q <;> cases r <;> cases s <;> cases t <;> norm_num [h, signBit]
  · simp [h]

end RankTransfer.Qubits.Concentrate
