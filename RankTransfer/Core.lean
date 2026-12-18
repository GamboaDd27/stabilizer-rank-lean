module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
Rank means membership in a span of r atoms. In the stabilizer application the
atoms are all scalar multiples of stabilizer states, including zero. Using the
cone allows zero-probability branches without any exceptions.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace
open Real
namespace RankTransfer

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {S : E → Prop} {T : F → Prop} {r : ℕ} {δ : ℝ}

def RankLE (S : E → Prop) (r : ℕ) (v : E) : Prop :=
  ∃ s : Fin r → E, (∀ i, S (s i)) ∧ v ∈ Submodule.span ℂ (Set.range s)

def Approx (S : E → Prop) (r : ℕ) (δ : ℝ) (x : E) : Prop :=
  ∃ v, RankLE S r v ∧ ‖x - v‖ ≤ δ

theorem RankLE.map {v : E} (h : RankLE S r v) (L : E →ₗ[ℂ] F)
    (hfree : ∀ s, S s → T (L s)) : RankLE T r (L v) := by
  obtain ⟨s, hs, hv⟩ := h
  refine ⟨L ∘ s, fun i => hfree _ (hs i), ?_⟩
  have hle : Submodule.span ℂ (Set.range s) ≤
      (Submodule.span ℂ (Set.range (L ∘ s))).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span (show L (s i) ∈ Set.range (L ∘ s) from ⟨i, rfl⟩)
  exact hle hv

theorem Approx.project [FiniteDimensional ℂ E] {x : E} (h : Approx S r δ x) :
    ∃ v, RankLE S r v ∧ ‖x - v‖ ≤ δ ∧ ‖v‖ ≤ ‖x‖ := by
  obtain ⟨w, ⟨s, hs, hw⟩, hdist⟩ := h
  let V := Submodule.span ℂ (Set.range s)
  refine ⟨V.starProjection x, ⟨s, hs, ?_⟩, ?_, V.norm_starProjection_apply_le x⟩
  · rw [Submodule.starProjection_apply]
    exact (V.orthogonalProjectionOnto x).property
  · rw [← dist_eq_norm, V.dist_starProjection_eq_infDist]
    exact (Metric.infDist_le_dist_of_mem (show w ∈ V from hw)).trans
      (by rwa [dist_eq_norm])

/-- The completeness identity is stated as equality of the total squared norm,
    for every vector. The finite index records the entire classical transcript. -/
structure Instrument (S : E → Prop) (T : F → Prop) (Y : Type) [Fintype Y] where
  op : Y → E →ₗ[ℂ] F
  complete : ∀ v, ∑ y, ‖op y v‖ ^ 2 = ‖v‖ ^ 2
  free : ∀ y s, S s → T (op y s)

namespace Instrument
variable {Y X : Type} [Fintype Y] [Fintype X] (D : Instrument S T Y)

/-- The norm squared of this vector is the probability of the test t. -/
def amp (t : F) (v : E) : EuclideanSpace ℂ Y :=
  WithLp.toLp 2 fun y => ⟪t, D.op y v⟫_ℂ

theorem amp_sq (t : F) (v : E) :
    ‖D.amp t v‖ ^ 2 = ∑ y, ‖⟪t, D.op y v⟫_ℂ‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq _

theorem amp_sub (t : F) (v w : E) :
    D.amp t (v - w) = D.amp t v - D.amp t w := by
  ext y
  simp [amp, inner_sub_right]

theorem amp_contraction {t : F} (ht : ‖t‖ = 1) (v : E) : ‖D.amp t v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [D.amp_sq, ← D.complete v]
  refine Finset.sum_le_sum fun y _ => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  simpa [ht] using norm_inner_le_norm t (D.op y v)

theorem bound {v : E} {t : F} {q : ℝ} (hv : RankLE S r v)
    (h : ∀ w, RankLE T r w → ‖⟪t, w⟫_ℂ‖ ^ 2 ≤ (r : ℝ) * q * ‖w‖ ^ 2) :
    ‖D.amp t v‖ ^ 2 ≤ (r : ℝ) * q * ‖v‖ ^ 2 := by
  rw [D.amp_sq, ← D.complete v, Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => h _ (hv.map (D.op y) (D.free y))

/-- The proposed single-target transfer lemma. The max extends it to all errors. -/
theorem single [FiniteDimensional ℂ E] {x : E} {t : F} {q : ℝ}
    (hx : ‖x‖ = 1) (ht : ‖t‖ = 1) (hq : 0 ≤ q)
    (h : ∀ w, RankLE T r w → ‖⟪t, w⟫_ℂ‖ ^ 2 ≤ (r : ℝ) * q * ‖w‖ ^ 2)
    (ha : Approx S r δ x) :
    max 0 (‖D.amp t x‖ - δ) ^ 2 ≤ (r : ℝ) * q := by
  obtain ⟨v, hv, he, hn⟩ := ha.project
  have hdiff := (D.amp_contraction ht (x - v)).trans he
  rw [D.amp_sub] at hdiff
  have hle : max 0 (‖D.amp t x‖ - δ) ≤ ‖D.amp t v‖ :=
    max_le (norm_nonneg _) (by linarith [norm_sub_norm_le (D.amp t x) (D.amp t v)])
  have hsq : ‖v‖ ^ 2 ≤ 1 := by
    rw [hx] at hn
    simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hn
  exact ((sq_le_sq₀ (le_max_left _ _) (norm_nonneg _)).mpr hle).trans
    ((D.bound hv h).trans (mul_le_of_le_one_right (by positivity) hsq))

theorem total (b : OrthonormalBasis X ℂ F) (v : E) :
    ∑ a, ‖D.amp (b a) v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp_rw [D.amp_sq]
  rw [Finset.sum_comm]
  simp_rw [b.sum_sq_norm_inner_right]
  exact D.complete v

/-- Hellinger distance contracts under the instrument and a basis measurement. -/
theorem hellinger (b : OrthonormalBasis X ℂ F) (x v : E) :
    ∑ a, (‖D.amp (b a) x‖ - ‖D.amp (b a) v‖) ^ 2 ≤ ‖x - v‖ ^ 2 := by
  rw [← D.total b (x - v)]
  apply Finset.sum_le_sum
  intro a _
  rw [D.amp_sub]
  exact sq_le_sq' (abs_le.mp (abs_norm_sub_norm_le _ _)).1
    (abs_le.mp (abs_norm_sub_norm_le _ _)).2

/-- Whole-basis transfer. No bound on the norm of the approximant is needed.
    The loss is the square of the sum of the square roots of the true probabilities. -/
theorem whole (b : OrthonormalBasis X ℂ F) {x : E} {q : ℝ}
    (hx : ‖x‖ = 1) (hq : 0 ≤ q)
    (h : ∀ a w, RankLE T r w → ‖⟪b a, w⟫_ℂ‖ ^ 2 ≤ (r : ℝ) * q * ‖w‖ ^ 2)
    (ha : Approx S r δ x) :
    1 - δ ^ 2 ≤ (r : ℝ) * q * (∑ a, ‖D.amp (b a) x‖) ^ 2 := by
  obtain ⟨v, hv, he⟩ := ha
  have hd := (D.hellinger b x v).trans
    ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans he)).mpr he)
  simp_rw [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, D.total, hx] at hd
  let C := Real.sqrt ((r : ℝ) * q)
  have hc : C ^ 2 = (r : ℝ) * q := Real.sq_sqrt (by positivity)
  have hsum : ∑ a, ‖D.amp (b a) x‖ * ‖D.amp (b a) v‖ ≤
      (∑ a, ‖D.amp (b a) x‖) * (C * ‖v‖) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, hc]
    exact D.bound hv (h a)
  rw [← hc]
  nlinarith only [hd, hsum, sq_nonneg (‖v‖ - C * ∑ a, ‖D.amp (b a) x‖)]

end Instrument
end RankTransfer

