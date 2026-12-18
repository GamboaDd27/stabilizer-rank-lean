module

public import RankTransfer.Universal
/-!
A heralded pure output can be used directly, without repeating until success.
The number of surviving outputs may vary with the full classical transcript.
-/
@[expose] public section
noncomputable section
open Real
open scoped InnerProductSpace
namespace RankTransfer.Flagged
variable {k r n : ℕ} {T : Family Bool}

def loss (t : Ket Bool) : ℝ := (∑ a, ‖t a‖) ^ 2 / seedWeight 1

private theorem overlap_cost {I : Type} [Fintype I] {v : Ket I} (u : Ket I)
    {q : ℝ} (hq : 0 ≤ q) (h : ∀ a, ‖v a‖ ^ 2 ≤ q * ‖v‖ ^ 2) :
    ‖u‖ ^ 2 - q * (∑ a, ‖u a‖) ^ 2 ≤ ‖u - v‖ ^ 2 := by
  have hh : RCLike.re ⟪u, v⟫_ℂ ≤ (∑ a, ‖u a‖) * (√q * ‖v‖) := by
    apply (RCLike.re_le_norm _).trans
    rw [PiLp.inner_apply, Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun a _ => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hq]
    exact h a
  rw [norm_sub_sq (𝕜 := ℂ)]
  have hp := sq_nonneg (‖v‖ - (∑ a, ‖u a‖) * √q)
  rw [sub_sq, mul_pow, Real.sq_sqrt hq] at hp
  linarith only [hp, hh]

private theorem charge (t : Ket Bool) (ht : ‖t‖ = 1) (c : ℂ) :
    (∑ a, ‖(c • copies k t) a‖) ^ 2 / seedWeight k =
      ‖c • copies k t‖ ^ 2 * loss t ^ k := by
  have hweight : seedWeight k = seedWeight 1 ^ k := by
    unfold seedWeight
    simp only [Nat.cast_one, mul_one, Real.rpow_mul_natCast (show (0 : ℝ) ≤ 2 by norm_num)]
  have hsum : (∑ a, ‖(c • copies k t) a‖) = ‖c‖ * (∑ a, ‖t a‖) ^ k := by
    simp only [PiLp.smul_apply, norm_smul, copies, tensor, norm_prod, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun _ : Fin k => fun a : Bool => ‖t a‖)]
    simp
  rw [hsum, hweight, norm_smul, copies_unit ht, mul_one, loss, div_pow, mul_pow,
      ← pow_mul, ← pow_mul, Nat.mul_comm k 2, mul_div_assoc]

theorem branch {u v : Ket (Bits k)} {t : Ket Bool}
    (hs : SeedFamily T) (hz : ∀ k, ZClosed (T k)) (ht : ‖t‖ = 1)
    (hu : ∃ c : ℂ, u = c • copies k t) (hv : RankLE (T k) r v) (hr : 1 ≤ r) :
    ‖u‖ ^ 2 - r * (‖u‖ ^ 2 * loss t ^ k) ≤ ‖u - v‖ ^ 2 := by
  by_cases hk : 0 < k
  · obtain ⟨c, rfl⟩ := hu
    rw [← charge t ht c, div_eq_mul_inv, ← mul_assoc, mul_right_comm (r : ℝ)]
    apply overlap_cost _ (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (seed_pos k).le))
    intro a
    simpa only [basis_coeff] using (hs k hk).orbit (hz k) a v hv
  · have he : k = 0 := by omega
    subst k
    rw [pow_zero, mul_one]
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    exact (sub_nonpos.mpr (le_mul_of_one_le_left (sq_nonneg _) hr')).trans (sq_nonneg _)

variable {Y : Type} [Fintype Y]

def count (ok : Y → Bool) (y : Words n Y) := ∑ i, if ok (y i) then 1 else 0

theorem moment (ok : Y → Bool) (p : Y → ℝ) (hp : ∑ y, p y = 1)
    (q : ℝ) (n : ℕ) :
    (∑ y : Words n Y, (∏ i, p (y i)) * q ^ count ok y) =
    (1 - (∑ y, if ok y then p y else 0) * (1 - q)) ^ n := by
  have h1 : (∑ y, p y * q ^ (if ok y then 1 else 0 : ℕ)) =
      1 - (∑ y, if ok y then p y else 0) * (1 - q) := by
    rw [← hp, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    cases h : ok y <;> simp [hp]; ring
  conv_rhs =>
    rw [← h1, ← Fintype.card_fin n, ← Finset.card_univ, ← Finset.prod_const,
        Fintype.prod_sum (fun _ : Fin n => fun y => p y * q ^ (if ok y then 1 else 0 : ℕ))]
  simp_rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, count]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {S : E → Prop}

/-- One fixed finite heralded routine, used n times. Failures leave no output
    registers. The hypotheses specify the branch data and the independent law
    on x only. The completeness equation holds on every input. -/
theorem transfer {x : E} {δ : ℝ} {t : Ket Bool}
    (hs : SeedFamily T) (hz : ∀ k, ZClosed (T k)) (ht : ‖t‖ = 1)
    (ok : Y → Bool) (p : Y → ℝ) (hp : ∑ y, p y = 1)
    (K : (y : Words n Y) → E →ₗ[ℂ] Ket (Bits (count ok y)))
    (complete : ∀ v, ∑ y, ‖K y v‖ ^ 2 = ‖v‖ ^ 2)
    (free : ∀ y s, S s → T (count ok y) (K y s))
    (law : ∀ y, ‖K y x‖ ^ 2 = ∏ i, p (y i))
    (out : ∀ y, ∃ c : ℂ, K y x = c • copies (count ok y) t)
    (hx : ‖x‖ = 1) (hr : 1 ≤ r) (ha : Approx S r δ x) :
    1 - δ ^ 2 ≤ (r : ℝ) * (1 - (∑ y, if ok y then p y else 0) * (1 - loss t)) ^ n := by
  obtain ⟨v, hv, he⟩ := ha
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun y _ =>
    branch hs hz ht (out y) (hv.map (K y) (free y)) hr)
  simp_rw [← map_sub] at hsum
  rw [Finset.sum_sub_distrib, complete, hx, ← Finset.mul_sum, complete] at hsum
  simp_rw [law] at hsum
  rw [moment ok p hp] at hsum
  have hsq := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans he)).mpr he
  linarith

end RankTransfer.Flagged

