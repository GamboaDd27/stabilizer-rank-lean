module

public import RankTransfer.Flagged
public import Mathlib.Analysis.Complex.ExponentialBounds
/-!
An eight-input example. The four numbers in a Bloch tuple are trace and
unnormalized X,Y,Z expectations. We verify the scalar evolution, including the
total probability, and a bound for a family of instruments with these branch data.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Face
open Real Flagged

structure W where
  t : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

/-- Even parity projection followed by CNOT decoding of two independent states. -/
def even (a b : W) : W :=
  ⟨(a.t*b.t + a.z*b.z)/2, (a.x*b.x - a.y*b.y)/2,
   (a.x*b.y + a.y*b.x)/2, (a.z*b.t + a.t*b.z)/2⟩

def rot (a : W) : W := ⟨a.t, a.z, a.x, a.y⟩
def flipRot (a : W) : W := ⟨a.t, a.z, -a.x, -a.y⟩
def face : W := ⟨1, √3/3, √3/3, √3/3⟩
def pair : W := even face face
def left : W := flipRot (even pair pair)
def right : W := rot (even (rot pair) (rot pair))
def output : W := even left right

theorem pair_eq : pair = ⟨2/3, 0, 1/3, √3/3⟩ := by
  unfold pair even face
  congr 1 <;> nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

theorem left_eq : left = ⟨7/18, 2*√3/9, 1/18, 0⟩ := by
  rw [left, pair_eq]
  unfold flipRot even
  congr 1 <;> nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

theorem right_eq : right = ⟨5/18, 4/18, 3/18, 0⟩ := by
  rw [right, pair_eq]
  unfold rot even
  congr 1 <;> nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

theorem output_eq :
    output = ⟨35/648, (16*√3-3)/648, (12*√3+4)/648, 0⟩ := by
  rw [output, left_eq, right_eq]
  unfold even
  congr 1 <;> ring

def infidelity : ℝ := (1 - (output.x + output.y) / (output.t * √2)) / 2

theorem error_bound : infidelity ≤ 5261/10000000000 := by
  have h₃ : (173205080756/100000000000 : ℝ) ≤ √3 :=
    (sq_le_sq₀ (by norm_num) (sqrt_nonneg _)).mp (by rw [sq_sqrt (by norm_num)]; norm_num)
  have h₂ : √2 ≤ (141421356238/100000000000 : ℝ) :=
    sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h₂' : (0 : ℝ) < √2 := by positivity
  unfold infidelity
  rw [output_eq]
  change (1 - ((16*√3-3)/648 + (12*√3+4)/648) / (35/648 * √2)) / 2 ≤ _
  have hh : 1 - 2 * (5261/10000000000) ≤
      ((16*√3-3)/648 + (12*√3+4)/648) / (35/648 * √2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  linarith

/-- The per-success multiplier in the rank upper bound on squared fidelity. -/
theorem loss_bound {t : Ket Bool} (ht : ‖t‖ = 1)
    (he : ‖t true‖ ^ 2 = infidelity) : loss t ≤ 9991/10000 := by
  have hx : ‖t true‖ ≤ (726/1000000 : ℝ) :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [he]; linarith [error_bound])
  have hh := EuclideanSpace.norm_sq_eq t
  rw [ht, Fintype.sum_bool] at hh
  have hy : ‖t false‖ ≤ 1 := by nlinarith [sq_nonneg ‖t true‖]
  have hw : (1002358 / 1000000 : ℝ) ≤ seedWeight 1 := by
    unfold seedWeight
    rw [Nat.cast_one, mul_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact le_trans (by linarith [Real.log_two_gt_d9]) (Real.add_one_le_exp _)
  unfold loss
  rw [Fintype.sum_bool]
  apply (div_le_iff₀ (seed_pos 1)).mpr
  have hs := (sq_le_sq₀ (add_nonneg (norm_nonneg (t true)) (norm_nonneg (t false)))
      (show (0 : ℝ) ≤ 1 + 726/1000000 by norm_num)).mpr (by linarith)
  linarith

def base : ℝ := 1000048 / 1000000

theorem cost_bound {t : Ket Bool} (ht : ‖t‖ = 1)
    (he : ‖t true‖ ^ 2 = infidelity) :
    0 ≤ 1 - output.t * (1 - loss t) ∧
    1 - output.t * (1 - loss t) ≤ base⁻¹ := by
  have h0 : 0 ≤ loss t := div_nonneg (sq_nonneg _) (seed_pos 1).le
  have h := loss_bound ht he
  rw [output_eq]
  change 0 ≤ 1 - 35/648 * (1 - loss t) ∧ 1 - 35/648 * (1 - loss t) ≤ base⁻¹
  unfold base
  constructor <;> norm_num <;> linarith



/-- A precise interface for the physical eight-to-one instrument, repeated n
    times. The witness records all outcomes, with surviving qubits compacted. -/
structure Runs {A : Type} [Fintype A] (S : Family A) (T : Family Bool) (x : Ket A)
    (n : ℕ) where
  outcomes : ℕ
  ok : Fin outcomes → Bool
  p : Fin outcomes → ℝ
  total : ∑ y, p y = 1
  success : (∑ y, if ok y then p y else 0) = output.t
  t : Ket Bool
  unit : ‖t‖ = 1
  err : ‖t true‖ ^ 2 = infidelity
  K : (y : Words n (Fin outcomes)) → Ket (Words (n * 8) A) →ₗ[ℂ] Ket (Bits (count ok y))
  complete : ∀ v, ∑ y, ‖K y v‖ ^ 2 = ‖v‖ ^ 2
  free : ∀ y s, S (n * 8) s → T (count ok y) (K y s)
  law : ∀ y, ‖K y (copies (n * 8) x)‖ ^ 2 = ∏ i, p (y i)
  out : ∀ y, ∃ c : ℂ, K y (copies (n * 8) x) = c • copies (count ok y) t

theorem explicit {A : Type} [Fintype A] {S : Family A} {T : Family Bool} {x : Ket A}
    {δ : ℝ} {m : ℕ} (hs : SeedFamily T) (hz : ∀ k, ZClosed (T k))
    (hc : SliceClosed S) (hb : BasisClosed S) (hx : ‖x‖ = 1)
    (D : Runs S T x (m / 8)) (hd : 0 ≤ δ) (hlt : δ < 1) :
    (1 - δ ^ 2) * base ^ (m / 8) ≤ (chi (S m) δ (copies m x) : ℝ) := by
  let r := chi (S m) δ (copies m x)
  have ha : Approx (S m) r δ (copies m x) := chi_attained hb hd _
  have hr : 1 ≤ r := by
    by_contra h
    have he : r = 0 := by omega
    rw [he] at ha
    obtain ⟨v, ⟨s, _, hv⟩, hdv⟩ := ha
    have hzero : Set.range s = ∅ := by ext a; simp
    rw [hzero, Submodule.span_empty, Submodule.mem_bot] at hv
    rw [hv, sub_zero, copies_unit hx] at hdv
    exact hlt.not_ge hdv
  have hlen : m / 8 * 8 + m % 8 = m := by omega
  have ha' : Approx (S (m / 8 * 8 + m % 8)) r δ (copies (m / 8 * 8 + m % 8) x) := by
    rw [hlen]
    exact ha
  have hh := transfer hs hz D.unit D.ok D.p D.total D.K D.complete D.free D.law D.out
    (copies_unit hx _) hr (ha'.discard hc hx)
  rw [D.success] at hh
  obtain ⟨h₀,h₁⟩ := cost_bound D.unit D.err
  have hbse : 0 < base := by unfold base; norm_num
  have hu := hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ _)
    (Nat.cast_nonneg r))
  rw [inv_pow, ← div_eq_mul_inv] at hu
  exact (le_div_iff₀ (pow_pos hbse _)).mp hu

end RankTransfer.Face

