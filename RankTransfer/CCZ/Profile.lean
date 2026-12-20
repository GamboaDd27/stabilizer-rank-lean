module

public import RankTransfer.CCZ.Syndrome

/-!
On identical inputs, the odd-parity projection has just two
amplitudes. Its nonconstant part is supported on the six-bit
words of weight zero, one or six.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits.Concentrate
open Pauli Distill Complex Concentration

def wt (z : Triple) : ℕ := (z 0).toNat + (z 1).toNat + (z 2).toNat

def signal (v : Ket Bool) : ℂ :=
  let a := v false
  let b := v true
  (↑(Real.sqrt 2) / 2 : ℂ) * (a*b) * (a^2 - b^2)^2 * (a^2 + b^2)

def background (v : Ket Bool) : ℂ :=
  let a := v false
  let b := v true
  (↑(Real.sqrt 2) / 2 : ℂ) * (a^5*b^3 + a^3*b^5)

def profile (D B : ℂ) (u z : Triple) : ℂ :=
  B + if wt u + wt z ≤ 1 ∨ wt u + wt z = 6 then D else 0

private theorem weights (v : Ket Bool) (u : Triple) :
    wt u ≤ 3 ∧ parity u = decide (wt u % 2 = 1) ∧
    ∀ t : Bool, v (t ^^ u 0) * (v (t ^^ u 1) * v (t ^^ u 2)) =
      v t ^ (3 - wt u) * v (!t) ^ wt u := by
  obtain ⟨a,b,c,rfl⟩ := triple_cases u
  cases a <;> cases b <;> cases c <;> simp [wt, parity, pow_succ, mul_comm, mul_assoc, mul_left_comm]

private theorem entry (v : Ket Bool) (t : Bool) (u z : Triple) :
    copies 8 v (word true t (u,z)) =
      v t * (v t ^ (3 - wt u) * v (!t) ^ wt u) * (v t ^ (3 - wt z) * v (!t) ^ wt z) *
        v (t ^^ true ^^ parity u ^^ parity z) := by
  rw [← (weights v u).2.2, ← (weights v z).2.2]
  simp [copies, tensor, Fin.prod_univ_succ, word]
  ring

set_option maxHeartbeats 900000 in
theorem projected (v : Ket Bool) (u z : Triple) :
    act (project true) (copies 8 v) (u,z) = profile (signal v) (background v) u z := by
  simp only [act_apply, project, Finset.sum_mul, ite_mul, one_mul, zero_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Fintype.sum_bool, entry, (weights v u).2.1, (weights v z).2.1, profile]
  have hu := (weights v u).1
  have hz := (weights v z).1
  generalize wt u = m at *
  generalize wt z = n at *
  interval_cases m <;> interval_cases n <;>
    norm_num [h2, signBit, signal, background] <;> ring

end RankTransfer.Qubits.Concentrate
