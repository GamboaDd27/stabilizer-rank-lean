module

public import RankTransfer.CatalyticTransfer
public import RankTransfer.FaceTrials

/-!
Consequences of tensor powering. Eventual T hardness removes the factor five
in the finite product bound. The numerical T estimate also gives a separate
face-center rate via exact CCZ trials and catalysis.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits
open Pauli Concentration Real

/-- With a bound at all sufficiently large lengths, the product formula
holds at every positive length with no averaging loss. -/
theorem finite_transfer_of_exponent {g δ : ℝ} {k₀ k n : ℕ} {Y : Type} [Fintype Y]
    {p : Fin k → ℝ} {x : Q n} (D : Instrument (Ray n) (tRays k) Y)
    (hg : 0 < g) (h : ∀ l ≥ k₀, (2 : ℝ) ^ (g*l) ≤ (halfRank l : ℝ))
    (hk : 0 < k) (hx : ‖x‖ = 1) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (law : ∀ a, (∑ y, ‖D.op y x a‖ ^ 2) = ∏ i, if a i then p i else 1 - p i)
    (hd : 0 ≤ δ) :
    (1 - δ ^ 2) * (∏ i, (2 : ℝ) ^ g / (1 + 2 * √(p i * (1 - p i)))) ≤
      (chi (Ray n) δ x : ℝ) := by
  rw [← div_one (1 - δ ^ 2)]
  refine transfer_of_overlap D zero_lt_one (fun w hw => ?_) hx hp law
    (chi_attained (S := Ray) (fun _ a => Ray.basis a) hd x)
  have hb := Catalysis.t_from_exponent hg h k hk _ _ (hw.map (decode k) (fun _ hs => hs))
  rw [decode_zero, decode_sq, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_pow,
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_right_comm _ _ (‖w‖^2),
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hb
  rwa [one_mul]

/-- Express the T estimate in the common overlap convention. -/
theorem t_overlap_of_fidelity (seed : TFidelity) :
    Fidelity Ray magic ((2 : ℝ)^(-(3403/1000000 : ℝ))) := by
  intro k hk r v hv
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_pow,
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_right_comm _ _ (‖v‖^2),
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact seed k hk r v hv

theorem hard_of_t_fidelity (seed : TFidelity) : THard :=
  hardness_iff_t_overlap.mpr ⟨_, by positivity,
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num), t_overlap_of_fidelity seed⟩

theorem hard_of_ccz_fidelity (seed : CCZFidelity) : THard := by
  refine hardness_iff_ccz_overlap.mpr ⟨qCCZ, by unfold qCCZ; positivity, ?_, seed⟩
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))

/-- The exponent here is twice the T exponent. The separate CCZ estimate
in Section 7.1 has a larger exponent. -/
theorem ccz_overlap_of_t_fidelity (seed : TFidelity) :
    Fidelity (blocks 3) ccz ((2 : ℝ)^(-(6806/1000000 : ℝ))) := by
  have h := Catalysis.ccz_of_t (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)) (t_overlap_of_fidelity seed)
  rw [sq, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)] at h
  norm_num at h ⊢
  exact h

private theorem catalytic_floor :
    1001396 / 1000000 ≤ (1 - 8/27 * (1 - (2 : ℝ)^(-(6806/1000000 : ℝ))))⁻¹ := by
  let x : ℝ := 47175 / 10000000
  have hx : x ≤ Real.log 2 * (6806/1000000) := by
    unfold x
    linarith only [Real.log_two_gt_d9]
  have he : (1 + x / 16) ^ 16 ≤ (2 : ℝ) ^ (6806/1000000 : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := Real.one_add_div_pow_le_exp (m := 16) (x := x) (by unfold x; norm_num)
    simpa using h.trans (Real.exp_le_exp.mpr hx)
  have hq := one_div_le_one_div_of_le (by unfold x; positivity) he
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← one_div, ← one_div]
  apply (le_div_iff₀ (by linarith only [show 0 < 1 / (2 : ℝ) ^ (6806/1000000 : ℝ) by positivity])).mpr
  unfold x at hq
  linarith only [hq]

/-- Exact CCZ concentration followed by catalysis, using only T fidelity. -/
theorem face_catalytic_bound (seed : TFidelity) (m : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hl : δ < 1) :
    (1 - δ^2) * (1001396 / 1000000 : ℝ) ^ (m / 8) ≤
      (chi (blocks 1 m) δ (copies m faceKet) : ℝ) := by
  obtain ⟨D⟩ := face_trials (m / 8)
  rw [face_probability] at D
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) catalytic_floor _)
    (by nlinarith : 0 ≤ 1 - δ^2)).trans ?_
  exact rank_bound D (ccz_overlap_of_t_fidelity seed) face_unit ccz_unit (by positivity)
    (by norm_num) (by norm_num) (slice_blocks 1) (blocks_basis 1) hd hl

end RankTransfer.Qubits
