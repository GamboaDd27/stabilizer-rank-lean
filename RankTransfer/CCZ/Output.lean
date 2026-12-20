module

public import RankTransfer.CCZ.Readout
public import RankTransfer.CCZ.Profile

/-!
Odd Walsh outcomes cancel the background. The remaining vector has
values (±2, 1, 0, -1) by Hamming weight before the final Clifford.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits.Concentrate
open Pauli Distill Complex Concentration

def shape (r z : Triple) : ℂ :=
  if wt z = 0 then (if allOnes r then -2 else 2) else 2 - (wt z : ℂ)

private def hadScale : ℂ := ↑(Real.sqrt 2) / 2

private theorem observation (v : Ket Pair) (r z : Triple) :
    act (observe r) v z = ∑ u, Code.walsh r u * v (u,z) := by
  rw [act_apply, Fintype.sum_prod_type]
  simp [observe, ite_mul]

set_option maxHeartbeats 1600000 in
private theorem walsh_profile (D B : ℂ) (r z : Triple) (hr : parity r) :
    (∑ u, Code.walsh r u * profile D B u z) = hadScale^3 * D * shape r z := by
  rw [Code.triples]
  obtain ⟨a,b,c,rfl⟩ := triple_cases r
  obtain ⟨d,e,f,rfl⟩ := triple_cases z
  cases a <;> cases b <;> cases c <;> simp [parity] at hr
  all_goals
    cases d <;> cases e <;> cases f <;>
      simp [Code.walsh, Fin.prod_univ_succ, profile, wt, shape, allOnes, h2, signBit, hadScale] <;> ring

set_option maxHeartbeats 800000 in
private theorem decoded_shape (r b : Triple) :
    (∑ z, decode r b z * shape r z) =
      if b 0 && b 1 && b 2 then (-1 : ℂ) else 1 := by
  rw [Code.triples]
  obtain ⟨a,b,c,rfl⟩ := triple_cases b
  unfold decode shape adjust
  cases allOnes r <;> cases a <;> cases b <;> cases c <;>
    simp [wt, id2, parity, h2, signBit] <;> ring_nf <;> norm_num [sqrt2sq]

private theorem scale : hadScale^3 = (↑(Real.sqrt 8) : ℂ)⁻¹ := by
  have hs : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2^2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [hs, ofReal_mul, ofReal_ofNat]
  apply eq_inv_of_mul_eq_one_left
  unfold hadScale
  ring_nf
  rw [show (Real.sqrt 2 : ℂ)^4 = ((Real.sqrt 2 : ℂ)^2)^2 by ring, sqrt2sq]
  norm_num

theorem output (v : Ket Bool) (r : Triple) (hr : parity r) :
    act (secondStage.M r) (act (project true) (copies 8 v)) = signal v • ccz := by
  change act (mm (decode r) (observe r)) _ = _
  rw [act_mm]
  apply PiLp.ext; intro b
  rw [act_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [observation, projected, walsh_profile _ _ _ _ hr]
  conv_lhs => arg 2; ext z; rw [mul_left_comm]
  rw [← Finset.mul_sum, decoded_shape, scale]
  simp only [ccz, WithLp.ofLp_toLp, div_eq_mul_inv]
  ring

end RankTransfer.Qubits.Concentrate
