module

public import RankTransfer.CCZ.Output
public import RankTransfer.CCZ.Symmetry

/-!
A complete eight-to-three trial. Each of the twelve retained
transcripts has probability 2/81 on the face input.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits.Concentrate
open Pauli Distill Complex Concentration

open Parity (input bloch input_eq)

private theorem factors (v : Ket Bool) :
    ‖v false * v true‖^2 = ((bloch v).t^2 - (bloch v).z^2) / 4 ∧
    ‖v false ^ 2 - v true ^ 2‖^2 = (bloch v).t^2 - (bloch v).x^2 ∧
    ‖v false ^ 2 + v true ^ 2‖^2 = (bloch v).t^2 - (bloch v).y^2 := by
  simp only [bloch, Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem signal_sq (v : Ket Bool) :
    ‖signal v‖ ^ 2 = ((bloch v).t^2 - (bloch v).z^2) * ((bloch v).t^2 - (bloch v).x^2)^2 *
      ((bloch v).t^2 - (bloch v).y^2) / 8 := by
  obtain ⟨h₁,h₂,h₃⟩ := factors v
  have eh : ‖(↑(Real.sqrt 2) / 2 : ℂ)‖^2 = 1/2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs,
      Real.sq_sqrt (by norm_num)]
    norm_num
  unfold signal
  dsimp only
  rw [norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, norm_pow, eh, h₁, h₂, h₃]
  ring

theorem signal_mass : ‖signal input‖ ^ 2 = 2/81 := by
  rw [signal_sq, input_eq]
  norm_num [Face.face, div_pow, Real.sq_sqrt]

abbrev trial := firstStage.seq secondStage

theorem accepted (y : trial.Y) (hy : trial.ok y) :
    ∃ c : ℂ, act (trial.M y) (copies 8 input) = c • ccz ∧ ‖c‖^2 = 2/81 := by
  obtain ⟨s,r⟩ := y
  obtain ⟨hs,hr⟩ := Bool.and_eq_true_iff.mp hy
  obtain ⟨c,hc,he⟩ := first_success s hs
  refine ⟨c * signal input, ?_, by rw [norm_mul, hc, one_mul, signal_mass]⟩
  change act (mm (secondStage.M r) (firstMap s)) _ = _
  rw [act_mm, he, map_smul, output _ _ hr, smul_smul]

theorem success_probability :
    (∑ y, if trial.ok y then ‖act (trial.M y) (copies 8 input)‖^2 else 0) = 8/27 := by
  have e (y : trial.Y) : (if trial.ok y then ‖act (trial.M y) (copies 8 input)‖^2 else 0) =
      if trial.ok y then (2/81 : ℝ) else 0 := by
    split
    next h =>
      obtain ⟨c,he,hc⟩ := accepted y h
      rw [he, norm_smul, ccz_unit, mul_one, hc]
    · rfl
  simp_rw [e]
  change (∑ y : (Bool × Bool) × Triple, if (y.1.1 || y.1.2) && parity y.2 then
    (2/81 : ℝ) else 0) = _
  simp only [Fintype.sum_prod_type, Code.triples, Fintype.sum_bool]
  norm_num [parity]

end RankTransfer.Qubits.Concentrate
