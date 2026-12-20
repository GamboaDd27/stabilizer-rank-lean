module

public import RankTransfer.CCZ.Cycle

/-!
The three accepted syndrome maps agree on the face state up to phase.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace RankTransfer.Qubits.Concentrate
open Pauli Distill Complex Concentration

open Parity (input input_unit)

private theorem invariant : ∃ c : ℂ, ‖c‖ = 1 ∧ act turn input = c • input := by
  let w := ((↑(Real.sqrt 3) : ℂ) - 1) * (1 + I) / 2
  let c := turn false false + turn false true * w
  have hr : input true = input false * w := Parity.input_ratio
  have hs : (Real.sqrt 3 : ℂ)^2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num), ofReal_ofNat]
  have e : turn true false + turn true true * w = c * w := by
    simp [c, turn, h2, signBit, w]
    ring_nf
    simp [hs, I_sq]
    ring
  have he : act turn input = c • input := by
    apply PiLp.ext; intro b
    rw [act_apply, Fintype.sum_bool, PiLp.smul_apply, smul_eq_mul]
    cases b
    · rw [hr]; unfold c; ring
    · rw [hr, mul_left_comm c, ← e]; ring
  have h : IsTP (fun _ : Unit => turn) := by
    intro i j
    cases i <;> cases j <;> simp [gram, turn, h2, signBit, map_ofNat] <;>
      ring_nf <;> norm_num [I_sq, sqrt2sq]
  have hn := h.complete input
  rw [Fintype.sum_unique, he, norm_smul, input_unit, mul_one] at hn
  exact ⟨c, (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hn, he⟩

private theorem eight_invariant :
    ∃ c : ℂ, ‖c‖ = 1 ∧ act (eight turn) (copies 8 input) = c • copies 8 input := by
  obtain ⟨c,hc,he⟩ := invariant
  refine ⟨c^8, by simp [norm_pow, hc], ?_⟩
  apply PiLp.ext; intro b
  refine (parallel_entry (fun _ : Fin 8 => fun _ : Unit => turn)
    (fun _ => input) (fun _ => ()) b).trans ?_
  simp [he, copies, tensor, Finset.prod_mul_distrib]

theorem first_success (s : Bool × Bool) (h : firstStage.ok s) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ act (firstMap s) (copies 8 input) =
      c • act (project true) (copies 8 input) := by
  obtain ⟨c,hc,he⟩ := eight_invariant
  rcases s with ⟨_ | _, _ | _⟩
  · contradiction
  · exact ⟨1, norm_one, (one_smul _ _).symm⟩
  · exact ⟨c,hc, by rw [firstMap, act_mm, he, map_smul]⟩
  · exact ⟨c*c,by rw [norm_mul, hc, one_mul], by
      rw [firstMap, act_mm, he, map_smul, act_mm, he, map_smul, smul_smul]⟩

end RankTransfer.Qubits.Concentrate
