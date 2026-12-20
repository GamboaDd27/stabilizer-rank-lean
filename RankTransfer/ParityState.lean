module

public import RankTransfer.ParityTree
public import RankTransfer.Concentration

/-!
Link the computational amplitudes of the circuit to the unnormalized
Bloch coordinates and the translated T coordinates used by Face.Runs.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits.Parity
open Real Complex Concentration

def input : Ket Bool :=
  permute (Equiv.funUnique (Fin 1) Bool).symm faceKet

theorem input_unit : ‖input‖ = 1 := by
  have h : ‖input‖ ^ 2 = ‖faceKet‖ ^ 2 := permute_sq _ _
  rw [face_unit] at h
  nlinarith [norm_nonneg input]

def bloch (v : Ket Bool) : Face.W :=
  let a := v false
  let b := v true
  ⟨‖a‖^2 + ‖b‖^2, 2 * (a.re * b.re + a.im * b.im),
    2 * (a.re * b.im - a.im * b.re), ‖a‖^2 - ‖b‖^2⟩

theorem trace_eq (v : Ket Bool) : (bloch v).t = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool, add_comm]
  rfl

theorem input_ratio : input true = input false * (((↑(√3) : ℂ) - 1) * (1 + I) / 2) := by
  change (‖rawF‖ : ℂ)⁻¹ * _ = ((‖rawF‖ : ℂ)⁻¹ * 1) * _
  rw [mul_one]
  rfl

theorem input_eq : bloch input = Face.face := by
  have hr := input_ratio
  have ht := trace_eq input
  rw [input_unit, one_pow] at ht
  have hs : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have ha : ‖input true‖ ^ 2 = ‖input false‖ ^ 2 * (2 - √3) := by
    rw [hr, norm_mul, mul_pow]
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num
    nlinarith
  have hn : ‖input false‖^2 + ‖input true‖^2 = 1 := ht
  rw [ha] at hn
  have hm : ‖input false‖^2 * (√3 - 1) = √3/3 := by
    linear_combination (√3 / 3) * hn + (‖input false‖^2 / 3) * hs
  unfold bloch Face.face
  dsimp only
  congr 1
  · rw [hr, ← hm, Complex.sq_norm, Complex.normSq_apply]
    norm_num
    ring
  · rw [hr, ← hm, Complex.sq_norm, Complex.normSq_apply]
    norm_num
    ring
  · rw [ha, ← hm]; ring

theorem pair_eq (u v : Ket Bool) :
    bloch (pair false u v) = Face.even (bloch u) (bloch v) := by
  simp only [bloch, pair, Face.even, WithLp.ofLp_toLp, Complex.sq_norm, Complex.normSq_apply]
  simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

set_option maxHeartbeats 650000 in
theorem turn_eq (x : Bool) (v : Ket Bool) :
    bloch (turn x v) = if x then Face.flipRot (bloch v) else Face.rot (bloch v) := by
  have h : √2 ≠ 0 := by positivity
  cases x <;>
    simp only [bloch, turn, Face.flipRot, Face.rot, WithLp.ofLp_toLp, Complex.sq_norm,
      Complex.normSq_apply] <;> simp [phaseFactor, signBit] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> norm_num [Real.sq_sqrt] <;> ring

theorem accepted_eq : bloch (accepted input) = Face.output := by
  simp only [accepted, pair_eq, turn_eq, input_eq, Bool.false_eq_true,
    ite_false, ite_true]
  rfl

theorem success : ‖accepted input‖ ^ 2 = Face.output.t := by
  rw [← trace_eq, accepted_eq]

def coefficients (v : Ket Bool) : Ket Bool :=
  WithLp.toLp 2 fun b => ((↑(√2) : ℂ) * v false +
    signBit b true * (1-I) * v true) / 2

theorem expand (v : Ket Bool) : act (tmat ()) (coefficients v) = v := by
  have hh : (↑(√2) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  apply PiLp.ext
  intro b
  cases b <;> simp [coefficients, tmat, signBit] <;>
    ring_nf <;> simp [I_sq, hh] <;> ring

theorem bad_mass (v : Ket Bool) :
    ‖coefficients v true‖ ^ 2 =
      ((bloch v).t - ((bloch v).x + (bloch v).y) / √2) / 2 := by
  have hs : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
  rw [show (bloch v).t - ((bloch v).x + (bloch v).y) / √2 =
      (bloch v).t - ((bloch v).x + (bloch v).y) * (√2 / 2) by
    rw [div_eq_mul_inv, show (√2)⁻¹ = √2 / 2 by
      apply inv_eq_of_mul_eq_one_right
      nlinarith]]
  simp only [bloch, coefficients, WithLp.ofLp_toLp, Complex.sq_norm, Complex.normSq_apply]
  simp [signBit]
  ring_nf
  rw [hs]
  ring

theorem translated :
    ∃ (c : ℂ) (t : Ket Bool), ‖t‖ = 1 ∧ ‖t true‖ ^ 2 = Face.infidelity ∧
      accepted input = c • act (tmat ()) t ∧ ‖c‖^2 = Face.output.t := by
  let v := accepted input
  let w := coefficients v
  have hn : ‖w‖ ^ 2 = Face.output.t := by
    have h := tmat_tp.complete w
    rw [Fintype.sum_unique] at h
    change ‖act (tmat ()) (coefficients v)‖^2 = _ at h
    rw [expand] at h
    exact h.symm.trans success
  have hp : 0 < Face.output.t := by rw [Face.output_eq]; norm_num
  let c : ℂ := ‖w‖
  have hc : ‖c‖ = ‖w‖ := by simp [c]
  have h0 : c ≠ 0 := by
    intro he
    rw [he, norm_zero] at hc
    rw [← hc] at hn
    nlinarith
  refine ⟨c, c⁻¹ • w, ?_, ?_, ?_, by rw [hc, hn]⟩
  · rw [norm_smul, norm_inv, ← hc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  · rw [PiLp.smul_apply, norm_smul, norm_inv, mul_pow, inv_pow, hc, hn]
    change Face.output.t⁻¹ * ‖coefficients (accepted input) true‖ ^ 2 = _
    rw [bad_mass, accepted_eq, Face.infidelity]
    field_simp
  · rw [map_smul, smul_inv_smul₀ h0]
    exact (expand v).symm

end RankTransfer.Qubits.Parity
