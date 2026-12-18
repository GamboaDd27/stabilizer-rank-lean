module

public import RankTransfer.Density

/-!
The converse uses no hardness assumption. Keep the largest coordinates in a
product basis. A coefficient cutoff gives a finite bound for every t > 0
without asymptotics for binomial coefficients.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace RankTransfer.Products
open Real Qubits Pauli

section
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype I]
  {S : E → Prop} {δ : ℝ}

theorem truncate (B : OrthonormalBasis I ℂ E) (hb : ∀ i, S (B i))
    {x : E} (hx : ‖x‖ = 1) (hd : 0 < δ) :
    δ^2 * (chi S δ x : ℝ) ≤ (∑ i, ‖⟪B i, x⟫_ℂ‖)^2 := by
  classical
  let a := fun i => ⟪B i,x⟫_ℂ
  let L := ∑ i, ‖a i‖
  have hL : 0 < L := by
    have h : ∑ i, ‖a i‖ ^ 2 = 1 := by rw [B.sum_sq_norm_inner_right, hx, one_pow]
    obtain ⟨i,hi,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
    exact lt_of_lt_of_le (norm_pos_iff.mpr (fun hz => hne (by simp [hz])))
      (Finset.single_le_sum (f := fun i => ‖a i‖) (fun _ _ => norm_nonneg _) hi)
  let keep := Finset.univ.filter (fun i => δ^2 ≤ L * ‖a i‖)
  let v := ∑ i ∈ keep, a i • B i
  have hr : RankLE S keep.card v := by
    let e := (Fintype.equivFinOfCardEq (Fintype.card_coe keep)).symm
    refine ⟨fun j => B (e j).val, fun _ => hb _, ?_⟩
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨e.symm ⟨i,hi⟩, by simp⟩
  have he (i : I) : L * ‖⟪B i, x - v⟫_ℂ‖ ^ 2 ≤ δ^2 * ‖a i‖ := by
    have hv : ⟪B i,v⟫_ℂ = if i ∈ keep then a i else 0 := by
      unfold v
      rw [inner_sum]
      simp_rw [inner_smul_right, orthonormal_iff_ite.mp B.orthonormal, mul_ite, mul_one, mul_zero]
      exact Finset.sum_ite_eq _ _ _
    rw [inner_sub_right, hv]
    by_cases hi : i ∈ keep
    · rw [ite_eq_left hi]
      change L * ‖a i - a i‖ ^ 2 ≤ _
      rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
      positivity
    · have hi' : L * ‖a i‖ ≤ δ^2 :=
        le_of_not_ge fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      rw [ite_eq_right hi, sub_zero, sq ‖_‖, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hi' (norm_nonneg _)
  have hdv : ‖x-v‖ ≤ δ := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
    rw [← Finset.mul_sum, B.sum_sq_norm_inner_right, ← Finset.mul_sum, mul_comm (δ^2)] at h
    exact (sq_le_sq₀ (norm_nonneg _) hd.le).mp (le_of_mul_le_mul_left h hL)
  have hχ : chi S δ x ≤ keep.card :=
    Nat.sInf_le (s := {r | Approx S r δ x}) ⟨v,hr,hdv⟩
  calc
    _ ≤ δ^2 * (keep.card : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hχ) (sq_nonneg _)
    _ = ∑ _i ∈ keep, δ^2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ keep, L * ‖a i‖ := Finset.sum_le_sum (fun _ hi => (Finset.mem_filter.mp hi).2)
    _ ≤ ∑ i, L * ‖a i‖ := Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
    _ = _ := by rw [← Finset.mul_sum, sq]

end

variable {d m : ℕ} {δ t : ℝ}

theorem tensor_inner {A : Type} [Fintype A] (u v : Fin m → Ket A) :
    ⟪tensor u, tensor v⟫_ℂ = ∏ i, ⟪u i, v i⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, tensor, map_prod,
    ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

abbrev LocalBasis (d : ℕ) := OrthonormalBasis (Bits d) ℂ (Q d)

def productVectors (B : Fin m → LocalBasis d) (z : Words m (Bits d)) :=
  tensor fun i => B i (z i)

theorem product_basis (B : Fin m → LocalBasis d) :
    ∃ W : OrthonormalBasis (Words m (Bits d)) ℂ (Ket (Words m (Bits d))),
      ∀ z, W z = productVectors B z := by
  have hon : Orthonormal ℂ (productVectors B) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    rw [productVectors, productVectors, tensor_inner]
    simp_rw [fun a => orthonormal_iff_ite.mp (B a).orthonormal (i a) (j a)]
    rw [Fintype.prod_boole]
    simp only [← funext_iff]
  have hsp := hon.linearIndependent.span_eq_top_of_card_eq_finrank' finrank_euclideanSpace.symm
  refine ⟨OrthonormalBasis.mk hon hsp.ge, fun z => ?_⟩
  rw [OrthonormalBasis.coe_mk]

/-- Standard structural facts: any nearest ray extends to a stabilizer
orthonormal basis, and tensor products of stabilizer rays are stabilizer rays. -/
structure BasisLaws (d : ℕ) : Prop where
  nearest : ∀ x : Q d, ‖x‖ = 1 → ∃ B : LocalBasis d, (∀ z, Ray d (B z)) ∧
    ‖⟪B (zeroWord d), x⟫_ℂ‖ ^ 2 = 1 - gap x
  product : ∀ m : ℕ, ∀ v : Fin m → Q d, (∀ i, Ray d (v i)) → blocks d m (tensor v)

def dim (d : ℕ) : ℝ := Fintype.card (Bits d)

theorem dim_pos (d : ℕ) : 0 < dim d := by
  unfold dim
  exact_mod_cast Fintype.card_pos

theorem local_cost (B : LocalBasis d) {x : Q d} (hx : ‖x‖ = 1)
    (hnear : ‖⟪B (zeroWord d), x⟫_ℂ‖^2 = 1 - gap x) (ht : 0 < t) :
    (∑ z, ‖⟪B z,x⟫_ℂ‖)^2 ≤ Real.exp (t + dim d / t * gap x) := by
  let s := Finset.univ.erase (zeroWord d)
  let a := fun z => ‖⟪B z,x⟫_ℂ‖
  let L := ∑ z ∈ s, a z
  have hs : ∑ z ∈ s, a z ^ 2 = gap x := by
    have he := Finset.add_sum_erase (Finset.univ : Finset (Bits d))
      (fun z => ‖⟪B z,x⟫_ℂ‖ ^ 2) (Finset.mem_univ (zeroWord d))
    rw [B.sum_sq_norm_inner_right, hx, hnear] at he
    unfold a s
    linarith
  have hsq : L^2 ≤ dim d * gap x := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) a
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hs] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_univ _)) (gap_bounds hx).1)
  have hc : 2*L ≤ t + dim d / t * gap x := by
    rw [div_mul_eq_mul_div, add_div' _ _ _ ht.ne']
    apply (le_div_iff₀ ht).mpr
    nlinarith [sq_nonneg (L-t)]
  have ha : a (zeroWord d) ≤ 1 := by
    simpa [hx, B.norm_eq_one] using norm_inner_le_norm (𝕜 := ℂ) (B (zeroWord d)) x
  have hle : ∑ z, a z ≤ Real.exp L := by
    rw [← Finset.add_sum_erase _ a (Finset.mem_univ (zeroWord d))]
    exact le_trans (by change a _ + L ≤ L + 1; linarith) (Real.add_one_le_exp _)
  apply (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hle 2).trans
  rw [sq, ← Real.exp_add, ← two_mul]
  exact Real.exp_le_exp.mpr hc

end RankTransfer.Products
