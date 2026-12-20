module

public import RankTransfer.Truncation

/-!
Products of different pure blocks, with a fixed number of qubits per block.
The rows may change with m. Only the sufficiency direction requires T hardness.
The paper reduces variable bounded widths to this model by padding with zeros.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace RankTransfer.Products
open Real Qubits Pauli

variable {d m : ℕ} {δ t : ℝ}

/-- Finite upper bound for an arbitrary product. Multiplying by δ² avoids
division by the error in the result. The auxiliary t is any positive real. -/
theorem product_upper (frames : BasisLaws d) (u : Fin m → Q d)
    (hu : ∀ i, ‖u i‖ = 1) (hd : 0 < δ) (ht : 0 < t) :
    δ^2 * (chi (blocks d m) δ (tensor u) : ℝ) ≤
      Real.exp (m*t + dim d/t * ∑ i, gap (u i)) := by
  choose B hb hnear using fun i => frames.nearest (u i) (hu i)
  obtain ⟨W,hw⟩ := product_basis B
  have hatom (z) : blocks d m (W z) := by
    rw [hw]
    exact frames.product m _ (fun i => hb i (z i))
  apply (truncate W hatom (tensor_unit hu) hd).trans
  simp_rw [hw, productVectors, tensor_inner, norm_prod]
  rw [← Fintype.prod_sum (fun i z => ‖⟪B i z, u i⟫_ℂ‖), ← Finset.prod_pow]
  have hsum : m*t + dim d/t * ∑ i, gap (u i) =
      ∑ i, (t + dim d/t * gap (u i)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ =>
    local_cost (B i) (hu i) (hnear i) ht

/-- A single sufficiently long row with exponential rank has a positive
mean gap. This finite implication gives both asymptotic directions. -/
theorem gap_at_scale (frames : BasisLaws d) (hd : 0 < δ) {c : ℝ} (hc : 0 < c) :
    ∃ a : ℝ, 0 < a ∧ ∃ n : ℕ, ∀ m ≥ n, ∀ u : Fin m → Q d, (∀ i, ‖u i‖ = 1) →
      (2 : ℝ) ^ (c*m) ≤ (chi (blocks d m) δ (tensor u) : ℝ) →
      a*m ≤ ∑ i, gap (u i) := by
  let t := Real.log 2 * c / 4
  have hlog := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have ht : 0 < t := by unfold t; positivity
  have hdim := dim_pos d
  obtain ⟨j,hj⟩ := exists_nat_ge (-(Real.log (δ^2)) / t)
  refine ⟨t^2 / dim d, by positivity, j, fun m hm₂ u hu hrank => ?_⟩
  have hlogδ : -(Real.log (δ^2)) ≤ m * t :=
    (div_le_iff₀ ht).mp (hj.trans (Nat.cast_le.mpr hm₂))
  have hlow : δ^2 * (2:ℝ) ^ (c*m) ≤ Real.exp (m*t + dim d/t * ∑ i, gap (u i)) :=
    (mul_le_mul_of_nonneg_left hrank (sq_nonneg δ)).trans
      (product_upper frames _ hu hd ht)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    ← Real.exp_log (show 0 < δ^2 by positivity), ← Real.exp_add, Real.exp_le_exp] at hlow
  have hident : Real.log 2 * (c*m) = 4*(m*t) := by unfold t; ring
  have hge : (m:ℝ)*t ≤ dim d/t * ∑ i, gap (u i) := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) ht.le]
  rw [div_mul_eq_mul_div, le_div_iff₀ ht] at hge
  rw [div_mul_eq_mul_div, div_le_iff₀ hdim]
  linarith

/-- This implication is independent of the T hypothesis and of distillation. -/
theorem exponential_to_gap (frames : BasisLaws d) (u : Rows d)
    (hu : ∀ m i, ‖u m i‖ = 1) (hd : 0 < δ)
    (h : Exponential u δ) : PositiveGap u := by
  obtain ⟨c,hc,n,hn⟩ := h
  obtain ⟨a,ha,j,hj⟩ := gap_at_scale frames hd hc
  refine ⟨a,ha,max n j,fun m hm => ?_⟩
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  exact hj m hm₂ (u m) (hu m) (hn m hm₁)

/-- Exact characterization at each fixed positive error below one. The sup
in gap ranges over unit vectors in the same concrete Clifford-generated cone
as the rank definition. PositiveGap is an eventual linear lower bound on
the sum of the gaps, equivalently a strictly positive lower limit of the mean. -/
theorem product_criterion (hd : 0 < d) (laws : Laws Ray)
    (drop : RestrictionClosed (blocks d)) (realize : SteaneImplementation d)
    (frames : BasisLaws d) (hard : THard) (u : Rows d)
    (hu : ∀ m i, ‖u m i‖ = 1) (hδ : 0 < δ) (hl : δ < 1) :
    Exponential u δ ↔ PositiveGap u :=
  ⟨exponential_to_gap frames u hu hδ,
    fun hp => uniform_to_exponential
      (positive_to_uniform hd laws drop realize hard u hu hp) hδ.le hl⟩

end RankTransfer.Products
