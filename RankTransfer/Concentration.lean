module

public import RankTransfer.Assembly

/-!
Exact outputs with a recorded success count. The operational data are explicit.
The probability formula used in the qubit application is that of J. Rizzo and
L. Leone, arXiv:2608.13376v2, Theorem 2. The CCZ overlap estimate is a separate
hypothesis from F. Labib and V. Russo, arXiv:2612.22763v1, Theorem 1.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace RankTransfer.Concentration
open Real Flagged

variable {A B : Type} [Fintype A] [Fintype B] {T : Family B}
  {τ : Ket B} {q δ : ℝ} {j r : ℕ}

def Fidelity (T : Family B) (τ : Ket B) (q : ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → ∀ r : ℕ, ∀ v, RankLE (T j) r v →
    ‖⟪copies j τ, v⟫_ℂ‖ ^ 2 ≤ (r : ℝ) * q^j * ‖v‖ ^ 2

/-- Fixed overhead in an overlap estimate, independent of the
number of successes. A single borrowed catalyst has such a cost. -/
def FidelityWithLoss (T : Family B) (τ : Ket B) (q C : ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → ∀ r : ℕ, ∀ v, RankLE (T j) r v →
    ‖⟪copies j τ, v⟫_ℂ‖ ^ 2 ≤ C * (r : ℝ) * q^j * ‖v‖ ^ 2

theorem Fidelity.withLoss (h : Fidelity T τ q) : FidelityWithLoss T τ q 1 := by
  simpa only [FidelityWithLoss, Fidelity, one_mul] using h

variable {C : ℝ}

theorem branch_with_loss (h : FidelityWithLoss T τ q C) (hC : 1 ≤ C) (ht : ‖τ‖ = 1) (hq : 0 ≤ q)
    {u v : Ket (Words j B)} (hu : ∃ c : ℂ, u = c • copies j τ)
    (hv : RankLE (T j) r v) (hr : 1 ≤ r) :
    ‖u‖ ^ 2 - C * (r : ℝ) * (‖u‖ ^ 2 * q ^ j) ≤ ‖u - v‖ ^ 2 := by
  by_cases hj : 0 < j
  · have hsq : ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ (C * (r : ℝ) * (‖u‖ ^ 2 * q ^ j)) * ‖v‖ ^ 2 := by
      obtain ⟨c,rfl⟩ := hu
      rw [inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow, norm_smul,
        copies_unit ht, mul_one]
      exact (mul_le_mul_of_nonneg_left (h j hj r v hv) (sq_nonneg ‖c‖)).trans_eq (by ring)
    let L := C * (r : ℝ) * (‖u‖ ^ 2 * q ^ j)
    have hl : 0 ≤ L := by unfold L; positivity
    have hlin : RCLike.re ⟪u, v⟫_ℂ ≤ √L * ‖v‖ := by
      apply (RCLike.re_le_norm _).trans
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt hl]
      exact hsq
    rw [norm_sub_sq (𝕜 := ℂ)]
    change ‖u‖ ^ 2 - L ≤ _
    nlinarith only [sq_nonneg (√L - ‖v‖), Real.sq_sqrt hl, hlin]
  · have he : j = 0 := by omega
    subst j
    rw [pow_zero, mul_one]
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hCr := one_le_mul_of_one_le_of_one_le hC hr'
    exact (sub_nonpos.mpr (le_mul_of_one_le_left (sq_nonneg _) hCr)).trans (sq_nonneg _)

theorem branch (h : Fidelity T τ q) (ht : ‖τ‖ = 1) (hq : 0 ≤ q)
    {u v : Ket (Words j B)} (hu : ∃ c : ℂ, u = c • copies j τ)
    (hv : RankLE (T j) r v) (hr : 1 ≤ r) :
    ‖u‖ ^ 2 - (r : ℝ) * (‖u‖ ^ 2 * q ^ j) ≤ ‖u - v‖ ^ 2 := by
  simpa only [one_mul] using branch_with_loss h.withLoss le_rfl ht hq hu hv hr

/-- The n repetitions have independent transcript probabilities on the true
input. Branch maps act on the full input space, including entangled vectors. -/
structure Runs (S : Family A) (T : Family B) (x : Ket A) (τ : Ket B)
    (b n : ℕ) (p : ℝ) where
  outcomes : ℕ
  ok : Fin outcomes → Bool
  prob : Fin outcomes → ℝ
  total : ∑ i, prob i = 1
  success : (∑ i, if ok i then prob i else 0) = p
  K : (y : Words n (Fin outcomes)) → Ket (Words (n*b) A) →ₗ[ℂ] Ket (Words (count ok y) B)
  complete : ∀ v, ∑ y, ‖K y v‖ ^ 2 = ‖v‖ ^ 2
  free : ∀ y s, S (n*b) s → T (count ok y) (K y s)
  law : ∀ y, ‖K y (copies (n*b) x)‖ ^ 2 = ∏ i, prob (y i)
  out : ∀ y, ∃ c : ℂ, K y (copies (n*b) x) = c • copies (count ok y) τ

variable {S : Family A} {x : Ket A} {b n m : ℕ} {p : ℝ}

theorem transfer_with_loss (D : Runs S T x τ b n p) (hs : FidelityWithLoss T τ q C) (hC : 1 ≤ C)
    (hx : ‖x‖ = 1) (ht : ‖τ‖ = 1) (hq : 0 ≤ q) (hr : 1 ≤ r)
    (ha : Approx (S (n*b)) r δ (copies (n*b) x)) :
    1 - δ ^ 2 ≤ C * (r : ℝ) * (1 - p * (1 - q)) ^ n := by
  obtain ⟨v, hv, he⟩ := ha
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun y _ =>
    branch_with_loss hs hC ht hq (D.out y) (hv.map (D.K y) (D.free y)) hr)
  simp_rw [← map_sub] at hsum
  rw [Finset.sum_sub_distrib, D.complete, copies_unit hx, ← Finset.mul_sum, D.complete] at hsum
  simp_rw [D.law] at hsum
  rw [moment D.ok D.prob D.total, D.success] at hsum
  have hsq := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans he)).mpr he
  linarith

theorem transfer (D : Runs S T x τ b n p) (hs : Fidelity T τ q)
    (hx : ‖x‖ = 1) (ht : ‖τ‖ = 1) (hq : 0 ≤ q) (hr : 1 ≤ r)
    (ha : Approx (S (n*b)) r δ (copies (n*b) x)) :
    1 - δ ^ 2 ≤ (r : ℝ) * (1 - p * (1 - q)) ^ n := by
  simpa only [one_mul] using transfer_with_loss D hs.withLoss le_rfl hx ht hq hr ha

theorem rank_bound_with_loss (D : Runs S T x τ b (m / b) p) (hs : FidelityWithLoss T τ q C) (hC : 1 ≤ C)
    (hx : ‖x‖ = 1) (ht : ‖τ‖ = 1) (hq : 0 < q) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hc : SliceClosed S) (hb : BasisClosed S) (hd : 0 ≤ δ) (hlt : δ < 1) :
    (1 - δ ^ 2) * (1 - p * (1 - q))⁻¹ ^ (m / b) ≤
      C * (chi (S m) δ (copies m x) : ℝ) := by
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
  have ha' : Approx (S (m / b * b + m % b)) r δ (copies (m / b * b + m % b) x) := by
    rw [Nat.mul_comm, Nat.div_add_mod]
    exact ha
  have hpos : 0 < 1 - p * (1 - q) := by
    rcases hp.eq_or_lt with h | h
    · rw [← h]; norm_num
    nlinarith [mul_pos h hq]
  rw [inv_pow, ← div_eq_mul_inv]
  exact (div_le_iff₀ (pow_pos hpos _)).mpr (transfer_with_loss D hs hC hx ht hq.le hr (ha'.discard hc hx))

theorem rank_bound (D : Runs S T x τ b (m / b) p) (hs : Fidelity T τ q)
    (hx : ‖x‖ = 1) (ht : ‖τ‖ = 1) (hq : 0 < q) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hc : SliceClosed S) (hb : BasisClosed S) (hd : 0 ≤ δ) (hlt : δ < 1) :
    (1 - δ ^ 2) * (1 - p * (1 - q))⁻¹ ^ (m / b) ≤
      (chi (S m) δ (copies m x) : ℝ) := by
  simpa only [one_mul] using rank_bound_with_loss D hs.withLoss le_rfl hx ht hq hp hp' hc hb hd hlt

open Pauli Qubits

def success8 (x y z : ℝ) : ℝ := (1 - x^6 - y^6 - z^6) / 3

theorem face_probability : success8 (√3/3) (√3/3) (√3/3) = 8/27 := by
  have h : (√3 / 3)^2 = 1/3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  unfold success8
  rw [show (√3 / 3)^6 = ((√3 / 3)^2)^3 by ring, h]
  norm_num

def ccz : Q 3 := WithLp.toLp 2 fun z =>
  (if z 0 && z 1 && z 2 then -1 else 1 : ℂ) / (↑(√8) : ℂ)

theorem ccz_unit : ‖ccz‖ = 1 := by
  have h (z : Bits 3) : ‖ccz z‖ ^ 2 = 1/8 := by
    unfold ccz
    simp only [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
    split <;> simp
  have hh : ‖ccz‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [h, Bits, Words]
  nlinarith [norm_nonneg ccz]

def qCCZ : ℝ := ((2 : ℝ) ^ (13612/1000000 : ℝ))⁻¹
def CCZFidelity : Prop := Fidelity (blocks 3) ccz qCCZ

def rawF : Q 1 := qubit 1 (((↑(√3) : ℂ) - 1) * (1 + Complex.I) / 2)
def faceKet : Q 1 := ((‖rawF‖ : ℂ)⁻¹) • rawF

theorem face_unit : ‖faceKet‖ = 1 := by
  have h : rawF ≠ 0 := by
    intro hz
    have hv := congrArg (fun w : Q 1 => w (zeroWord 1)) hz
    simp [rawF, qubit, zeroWord] at hv
  rw [faceKet, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

def FaceTrials : Prop := ∀ n, Nonempty (Runs (blocks 1) (blocks 3) faceKet ccz 8 n
  (success8 (√3/3) (√3/3) (√3/3)))

def faceBase : ℝ := (1 - 8/27 * (1 - qCCZ))⁻¹

theorem face_ccz_bound (seed : CCZFidelity) (drop : SliceClosed (blocks 1))
    (protocol : FaceTrials) (m : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hlt : δ < 1) :
    (1 - δ^2) * faceBase ^ (m / 8) ≤
      (chi (blocks 1 m) δ (copies m faceKet) : ℝ) := by
  obtain ⟨D⟩ := protocol (m/8)
  rw [face_probability] at D
  exact rank_bound D seed face_unit ccz_unit (by unfold qCCZ; positivity)
    (by norm_num) (by norm_num) drop (blocks_basis 1) hd hlt

/-- A rational lower bound on the exact real base, obtained without floats. -/
theorem face_floor : 100279 / 100000 ≤ faceBase := by
  have h : (1 + (9435119/1000000000 : ℝ) / 64) ^ 64 ≤
      (2 : ℝ) ^ (13612/1000000 : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h₁ := Real.one_add_div_pow_le_exp (m := 64) (x := 9435119/1000000000) (by norm_num)
    have hh : (9435119/1000000000 : ℝ) ≤ Real.log 2 * (13612/1000000) := by
      linarith only [Real.log_two_gt_d9]
    simpa only [Nat.cast_ofNat] using h₁.trans (Real.exp_le_exp.mpr hh)
  have hq : qCCZ ≤ ((1 + (9435119/1000000000 : ℝ) / 64) ^ 64)⁻¹ :=
    by simpa only [one_div, qCCZ] using one_div_le_one_div_of_le (by positivity) h
  have hq' : qCCZ ≤ (990609944 / 1000000000 : ℝ) := hq.trans (by norm_num)
  have hq0 : 0 < qCCZ := by unfold qCCZ; positivity
  unfold faceBase
  rw [← one_div]
  apply (le_div_iff₀ (by linarith only [hq0])).mpr
  linarith only [hq']

end RankTransfer.Concentration

namespace RankTransfer.Concentration
open Qubits

theorem face_ccz_floor (seed : CCZFidelity) (drop : SliceClosed (blocks 1))
    (protocol : FaceTrials) (m : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hlt : δ < 1) :
    (1 - δ^2) * (100279 / 100000 : ℝ) ^ (m / 8) ≤
      (chi (blocks 1 m) δ (copies m faceKet) : ℝ) :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) face_floor _)
    (by nlinarith : 0 ≤ 1 - δ^2)).trans (face_ccz_bound seed drop protocol m hd hlt)

end RankTransfer.Concentration
