module

public import RankTransfer.Core
/-!
Finite complex matrices in coordinates. A block has input alphabet A, transcript Y
and output basis B. The rows of a preparation circuit are written in the T basis.
That basis choice is for analysis and does not prescribe an extra physical gate.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace RankTransfer

abbrev Ket (A : Type) := EuclideanSpace ℂ A
abbrev Words (n : ℕ) (A : Type) := Fin n → A
abbrev Bits (n : ℕ) := Words n Bool

variable {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y] {k : ℕ}

def tensor (u : Fin k → Ket A) : Ket (Words k A) :=
  WithLp.toLp 2 fun a => ∏ i, u i (a i)

def copies (n : ℕ) (v : Ket A) : Ket (Words n A) := tensor fun _ => v

theorem tensor_unit {u : Fin k → Ket A} (hu : ∀ i, ‖u i‖ = 1) :
    ‖tensor u‖ = 1 := by
  have h : ‖tensor u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [tensor, WithLp.ofLp_toLp, norm_prod, ← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun i a => ‖u i a‖ ^ 2)]
    simp [← EuclideanSpace.norm_sq_eq, hu]
  nlinarith [norm_nonneg (tensor u)]

theorem copies_unit {v : Ket A} (hv : ‖v‖ = 1) (n : ℕ) : ‖copies n v‖ = 1 :=
  tensor_unit (fun _ => hv)

def act (M : B → A → ℂ) : Ket A →ₗ[ℂ] Ket B where
  toFun v := WithLp.toLp 2 fun b => ∑ a, M b a * v a
  map_add' v w := by
    apply PiLp.ext
    intro b
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    apply PiLp.ext
    intro b
    simp [Finset.mul_sum, mul_left_comm]

omit [Fintype B] in
@[simp] theorem act_apply (M : B → A → ℂ) (v : Ket A) (b : B) :
    act M v b = ∑ a, M b a * v a := rfl

/-- Entries of the sum of the Kraus adjoint products. -/
def gram (M : Y → B → A → ℂ) (i j : A) : ℂ :=
  ∑ y, ∑ b, conj (M y b i) * M y b j

/-- Completeness at the level of matrix entries. -/
def IsTP [DecidableEq A] (M : Y → B → A → ℂ) : Prop :=
  ∀ i j, gram M i j = if i = j then 1 else 0

private theorem complex_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

private theorem gram_expand (M : Y → B → A → ℂ) (v : Ket A) :
    ((∑ y, ‖act (M y) v‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, gram M i j * (conj (v i) * v j) := by
  simp only [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum, complex_sq, act_apply,
    map_sum, map_mul, Finset.sum_mul_sum]
  rw [Finset.sum_comm] -- output coordinate before transcript
  -- Move both input indices to the outside.
  conv_lhs =>
    arg 2; ext b
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2; ext b
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [gram, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem IsTP.complete [DecidableEq A] {M : Y → B → A → ℂ} (h : IsTP M)
    (v : Ket A) : ∑ y, ‖act (M y) v‖ ^ 2 = ‖v‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [gram_expand, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  simp_rw [complex_sq]
  simp [h _]

def parallel (M : Fin k → Y → B → A → ℂ)
    (y : Words k Y) (b : Words k B) (a : Words k A) : ℂ :=
  ∏ i, M i (y i) (b i) (a i)

omit [Fintype A] in
/-- Independent blocks remain trace preserving on arbitrary entangled inputs. -/
theorem parallel_tp [DecidableEq A] (M : Fin k → Y → B → A → ℂ)
    (h : ∀ i, IsTP (M i)) : IsTP (parallel M) := by
  intro a a'
  have hprod : gram (parallel M) a a' = ∏ i, gram (M i) (a i) (a' i) := by
    unfold gram parallel
    simp_rw [map_prod, ← Finset.prod_mul_distrib]
    rw [Fintype.prod_sum (fun i y => ∑ b, conj (M i y b (a i)) * M i y b (a' i))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.prod_sum (fun i b => conj (M i (y i) b (a i)) * M i (y i) b (a' i))]
  rw [hprod]
  simp_rw [fun i => h i (a i) (a' i)]
  rw [Fintype.prod_boole]
  simp only [← funext_iff]

omit [Fintype B] [Fintype Y] in
theorem parallel_entry (M : Fin k → Y → B → A → ℂ) (u : Fin k → Ket A)
    (y : Words k Y) (b : Words k B) :
    act (parallel M y) (tensor u) b = ∏ i, act (M i (y i)) (u i) (b i) := by
  simp only [act_apply, parallel, tensor, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum (fun i a => M i (y i) (b i) a * u i a)]

def prob (M : Y → B → A → ℂ) (u : Ket A) (b : B) : ℝ :=
  ∑ y, ‖act (M y) u b‖ ^ 2

omit [Fintype B] in
theorem prob_nonneg (M : Y → B → A → ℂ) (u : Ket A) (b : B) :
    0 ≤ prob M u b := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem prob_total [DecidableEq A] {M : Y → B → A → ℂ} (h : IsTP M)
    {u : Ket A} (hu : ‖u‖ = 1) : ∑ b, prob M u b = 1 := by
  unfold prob
  rw [Finset.sum_comm]
  simp_rw [← EuclideanSpace.norm_sq_eq, h.complete, hu, one_pow]

omit [Fintype B] in
theorem parallel_prob (M : Fin k → Y → B → A → ℂ) (u : Fin k → Ket A)
    (b : Words k B) : prob (parallel M) (tensor u) b =
      ∏ i, prob (M i) (u i) (b i) := by
  unfold prob
  simp_rw [parallel_entry, norm_prod, ← Finset.prod_pow]
  rw [Fintype.prod_sum (fun i y => ‖act (M i y) (u i) (b i)‖ ^ 2)]

theorem root_factor (M : Fin k → Y → B → A → ℂ) (u : Fin k → Ket A) :
    (∑ b, Real.sqrt (prob (parallel M) (tensor u) b)) =
      ∏ i, ∑ z, Real.sqrt (prob (M i) (u i) z) := by
  rw [Fintype.prod_sum (fun i z => Real.sqrt (prob (M i) (u i) z))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [parallel_prob, Real.sqrt_prod _ (fun i _ => prob_nonneg _ _ _)]

end RankTransfer

