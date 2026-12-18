module

public import RankTransfer.Universal

/-!
A deterministic version of the Clifford averaging step used in
Kalra and Sinha, arXiv:2503.04101, and by Labib and Russo, arXiv:2612.22763.
The hypothesis on A states the first moment, not a fidelity bound.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace

namespace RankTransfer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {S : E → Prop} {r s : ℕ} {u v t : E}

theorem RankLE.add (hu : RankLE S r u) (hv : RankLE S s v) :
    RankLE S (r+s) (u+v) := by
  obtain ⟨a, ha, hu⟩ := hu
  obtain ⟨b, hb, hv⟩ := hv
  refine ⟨Fin.append a b, fun i => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using ha i
    | right i => simpa only [Fin.append_right] using hb i
  · apply Submodule.add_mem
    · apply Submodule.span_mono _ hu
      rintro _ ⟨i, rfl⟩
      exact ⟨_, Fin.append_left a b i⟩
    · apply Submodule.span_mono _ hv
      rintro _ ⟨i, rfl⟩
      exact ⟨_, Fin.append_right a b i⟩

theorem RankLE.scale (c : ℂ) (hu : RankLE S r u) : RankLE S r (c • u) := by
  obtain ⟨a, ha, hu⟩ := hu
  exact ⟨a, ha, Submodule.smul_mem _ _ hu⟩

namespace Averaging
variable {I : Type} [Fintype I] [Nonempty I]

structure Orbit (S : E → Prop) (t : E) (I : Type) [Fintype I] where
  op : I → E →ₗ[ℂ] E
  free : ∀ i w, S w → S (op i w)
  iso : ∀ i w, ‖op i w‖ ^ 2 = ‖w‖ ^ 2
  center : ∀ w, ⟪t, w⟫_ℂ = 1 → ∑ i, (op i w - t) = 0
  fixes : ∀ i w, ⟪t, op i w⟫_ℂ = ⟪t, w⟫_ℂ

variable (O : Orbit S t I)
include O

private theorem next_step (ht : ‖t‖ = 1) (hu : ⟪t, u⟫_ℂ = 1) (w : E) :
    ∃ i, ‖w + (O.op i u - t)‖ ^ 2 ≤ ‖w‖ ^ 2 + ‖u‖ ^ 2 := by
  have hh : (∑ i, (⟪w, O.op i u - t⟫_ℂ).re) ≤ ∑ _i : I, (0 : ℝ) := by
    rw [← Complex.re_sum, ← inner_sum, O.center u hu]
    simp
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hh
  have hd : ‖O.op i u - t‖ ^ 2 = ‖u‖ ^ 2 - 1 := by
    rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), O.fixes, hu, ht, O.iso]
    norm_num
    ring
  refine ⟨i, ?_⟩
  rw [norm_add_sq (𝕜 := ℂ), hd]
  change ‖w‖ ^ 2 + 2 * (⟪w, O.op i u - t⟫_ℂ).re + _ ≤ _
  linarith

private theorem build_sum (ht : ‖t‖ = 1) (hu : ⟪t, u⟫_ℂ = 1)
    (hr : RankLE S r u) (n : ℕ) :
    ∃ z, RankLE S (n*r) z ∧ ‖z - (n : ℂ) • t‖ ^ 2 ≤ (n : ℝ) * ‖u‖ ^ 2 := by
  induction n with
  | zero =>
    refine ⟨0, ?_, by simp⟩
    rw [zero_mul]
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, Submodule.zero_mem _⟩
  | succ n ih =>
    obtain ⟨z, hz, hd⟩ := ih
    obtain ⟨i, hi⟩ := next_step O ht hu (z - (n : ℂ) • t)
    rw [Nat.succ_mul]
    refine ⟨z + O.op i u, hz.add (hr.map _ (O.free i)), ?_⟩
    rw [Nat.cast_succ, Nat.cast_succ, add_smul, one_smul,
      show z + O.op i u - ((n : ℂ) • t + t) = z - (n : ℂ) • t + (O.op i u - t) by abel]
    linarith

theorem half_to_overlap (ht : ‖t‖ = 1) {W : ℝ}
    (half : ∀ s, Approx S s (1/2) t → W ≤ (s : ℝ))
    (hv : RankLE S r v) :
    ‖⟪t, v⟫_ℂ‖ ^ 2 * W ≤ 5 * (r : ℝ) * ‖v‖ ^ 2 := by
  let c := ⟪t, v⟫_ℂ
  by_cases hc : c = 0
  · change ‖c‖ ^ 2 * W ≤ _
    rw [hc, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    positivity
  let w := c⁻¹ • v
  have hw : ⟪t, w⟫_ℂ = 1 := by
    rw [show w = c⁻¹ • v from rfl, inner_smul_right]
    exact inv_mul_cancel₀ hc
  have hw1 : 1 ≤ ‖w‖ := by simpa [ht, hw] using norm_inner_le_norm (𝕜 := ℂ) t w
  let n := ⌈4 * ‖w‖ ^ 2⌉₊
  have hn : 4 * ‖w‖ ^ 2 ≤ (n : ℝ) := Nat.le_ceil _
  have hn' : (n : ℝ) ≤ 5 * ‖w‖ ^ 2 := by
    have h : (n : ℝ) < 4 * ‖w‖ ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hpos : 0 < (n : ℝ) := by nlinarith
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  obtain ⟨z, hz, hd⟩ := build_sum O ht hw (hv.scale c⁻¹) n
  have ha : Approx S (n*r) (1/2) t := by
    refine ⟨_, hz.scale (n : ℂ)⁻¹, ?_⟩
    rw [norm_sub_rev, show (n : ℂ)⁻¹ • z - t =
      (n : ℂ)⁻¹ • (z - (n : ℂ) • t) by rw [smul_sub, inv_smul_smul₀ hne],
      norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hpos]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith only [hd, mul_le_mul_of_nonneg_left hn hpos.le]
  have hW := half _ ha
  rw [Nat.cast_mul] at hW
  have hnorm : ‖c‖ * ‖w‖ = ‖v‖ := by rw [← norm_smul, show w = c⁻¹ • v from rfl, smul_inv_smul₀ hc]
  calc
    _ ≤ ‖c‖ ^ 2 * (5 * ‖w‖ ^ 2 * r) :=
      mul_le_mul_of_nonneg_left (hW.trans (mul_le_mul_of_nonneg_right hn' (by positivity))) (sq_nonneg _)
    _ = 5 * (r : ℝ) * (‖c‖ * ‖w‖) ^ 2 := by ring
    _ = _ := by rw [hnorm]

end Averaging
end RankTransfer
