module

public import RankTransfer.Catalysis.Rank

/-!
The overlap of any rank-r vector with j CCZ states is bounded
by fixed-error rank on 2j+1 T states. The factor ten consists of
the averaging loss five and the rank cost two of the catalyst.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace RankTransfer.Qubits.Catalysis
open Pauli Distill Complex Concentration

open Concentrate (Triple)
variable {j l : ℕ}

private def allBranches (T : Trial (Source j) (Bits l)) :
    Ket (Words j Triple) →ₗᵢ[ℂ] Ket (T.Y × Bits l) where
  toFun v := WithLp.toLp 2 fun a => act (T.M a.1) (joint v) a.2
  map_add' v w := by
    have e : joint (v+w) = joint v + joint w := by
      apply PiLp.ext; intro a; simp [joint,mul_add]
    apply PiLp.ext; intro b
    simp only [e, map_add, PiLp.add_apply]
  map_smul' c v := by
    have e : joint (c • v) = c • joint v := by
      apply PiLp.ext; intro a; simp [joint,mul_left_comm]
    apply PiLp.ext; intro b
    simp only [e, map_smul, PiLp.smul_apply, RingHom.id_apply]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    exact (Finset.sum_congr rfl fun y _ => (EuclideanSpace.norm_sq_eq
      (act (T.M y) (joint v))).symm).trans ((T.tp.complete _).trans (joint_norm _))

private theorem overlap_sum (T : Trial (Source j) (Bits l))
    (hT : ∀ y, ∃ c : ℂ, act (T.M y) (start j) = c • copies l magic)
    (v : Ket (Words j Triple)) :
    ‖⟪copies j ccz,v⟫_ℂ‖^2 ≤ ∑ y, ‖⟪copies l magic,act (T.M y) (joint v)⟫_ℂ‖^2 := by
  choose c hc using hT
  let a : Ket T.Y := WithLp.toLp 2 c
  let b : Ket T.Y := WithLp.toLp 2 fun y => ⟪copies l magic,act (T.M y) (joint v)⟫_ℂ
  have ha : ‖a‖ = 1 := by
    have h := T.tp.complete (start j)
    simp only [hc, norm_smul, magic_norm, mul_one] at h
    rw [start, joint_norm, copies_unit ccz_unit] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ((EuclideanSpace.norm_sq_eq a).trans h)
  have e : ⟪copies j ccz,v⟫_ℂ = ⟪a,b⟫_ℂ := by
    rw [← (allBranches T).inner_map_map, PiLp.inner_apply, Fintype.sum_prod_type,
      PiLp.inner_apply a b]
    refine Finset.sum_congr rfl fun y _ => ?_
    change (∑ z, ⟪act (T.M y) (start j) z, act (T.M y) (joint v) z⟫_ℂ) =
      ⟪c y, ⟪copies l magic,act (T.M y) (joint v)⟫_ℂ⟫_ℂ
    rw [← PiLp.inner_apply, hc, inner_smul_left, RCLike.inner_apply]
    ring
  rw [e]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg b)).mpr ?_ |>.trans_eq (EuclideanSpace.norm_sq_eq b)
  simpa [ha] using norm_inner_le_norm (𝕜 := ℂ) a b

/-- One catalyst gives a single factor of two for the entire batch.
The extra output T contributes a factor q, which we bound by one. -/
theorem ccz_of_t_with_loss {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (hf : Fidelity Ray magic q) : FidelityWithLoss (blocks 3) ccz (q^2) 2 := by
  intro j _ r v hv
  obtain ⟨T,hT⟩ := chain j
  refine (overlap_sum T hT v).trans ?_
  refine (Finset.sum_le_sum fun y _ =>
    hf (2*j+1) (by omega) _ _ (branch_rank _ (T.free y) hv)).trans ?_
  rw [← Finset.mul_sum, T.tp.complete, joint_norm, Nat.cast_add, pow_succ, pow_mul]
  have h := mul_le_of_le_one_right (pow_nonneg (pow_nonneg hq 2) j) hq₁
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (sq_nonneg _)

theorem ccz_from_half {r : ℕ} {v : Ket (Words j Triple)} (hv : RankLE (blocks 3 j) r v) :
    ‖⟪copies j ccz,v⟫_ℂ‖^2 * halfRank (2*j+1) ≤ 10 * (r : ℝ) * ‖v‖^2 := by
  obtain ⟨T,hT⟩ := chain j
  refine (mul_le_mul_of_nonneg_right (overlap_sum T hT v) (Nat.cast_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun y _ => computational_half (branch_rank _ (T.free y) hv)).trans_eq ?_
  rw [← Finset.mul_sum, T.tp.complete, joint_norm, Nat.cast_add]; ring

end RankTransfer.Qubits.Catalysis
