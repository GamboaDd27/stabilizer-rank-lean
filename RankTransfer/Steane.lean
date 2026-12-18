module

public import RankTransfer.Core
/-!
Scalar part of the preparation. The Steane map and the probability of acceptance
are the expressions of Reichardt, quant-ph/0411036, section II. Their realization
by a stabilizer circuit is a separate physical input. The variable u is the
square of one of the two equal nonzero Bloch coordinates after H twirling.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Steane
open Real

/-- x,y are the two largest absolute coordinates and z is allowed either sign. -/
theorem uniform_gap {x y z ε : ℝ} (hε : 0 < ε) (hm : x ≤ 1 - ε)
    (hy : 0 ≤ y) (hxy : y ≤ x) (hz : z ^ 2 ≤ y ^ 2)
    (hpure : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    1/4 < (1 + ε/2)/4 ∧ (1 + ε/2)/4 ≤ ((x+y)/2)^2 ∧ ((x+y)/2)^2 ≤ 1/2 := by
  have hx := hy.trans hxy
  have hx2 : x ^ 2 ≤ x := by nlinarith
  have hxy2 : y ^ 2 ≤ x * y := by nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · nlinarith
  · nlinarith [sq_nonneg (x - y), sq_nonneg z]

/-- Mixing with I/2 using a fixed coin makes the twirled coordinates identical. -/
theorem equalize {a u : ℝ} (ha : 0 ≤ a) (hu : 1/4 < u) (hle : u ≤ a ^ 2) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ p * a = √u := by
  have hpos : 0 < a := by nlinarith
  exact ⟨√u / a, by positivity, (div_le_one hpos).mpr
    (sqrt_le_iff.mpr ⟨ha, hle⟩), div_mul_cancel₀ _ hpos.ne'⟩

def num (u : ℝ) := u * (7 + 8 * u^2)
def den (u : ℝ) := 1 + 14 * u^2
def step (u : ℝ) := u * (num u / den u)^2
def accept (u : ℝ) := den u / 64
def err (u : ℝ) := (1 - √(2 * u)) / 2

theorem den_pos (u : ℝ) : 0 < den u := by unfold den; positivity
theorem step_bounds {u : ℝ} (hl : 1/4 ≤ u) (hu : u ≤ 1/2) :
    u + (u - 1/4) * (1 - 2*u) / 10 ≤ step u ∧ step u ≤ 1/2 := by
  have h0 : 0 ≤ u := by linarith
  have hd := den_pos u
  have hd5 : den u ≤ 5 := by unfold den; nlinarith
  have hfac : num u - den u = (1-u) * (1-2*u) * (4*u-1) := by
    unfold num den
    ring
  have hx : 0 ≤ (u - 1/4) * (1 - 2*u) :=
    mul_nonneg (by linarith) (by linarith)
  have hrat : 1 + (u - 1/4) * (1 - 2*u) * (2/5) ≤ num u / den u := by
    apply (le_div_iff₀ hd).mpr
    nlinarith only [hfac, mul_le_mul_of_nonneg_left hd5 hx,
      mul_le_mul_of_nonneg_left hu hx]
  constructor
  · unfold step
    have hs : 1 + (u - 1/4) * (1 - 2*u) * (2/5) ≤ (num u / den u)^2 := by
      nlinarith only [hrat, hx, sq_nonneg (num u / den u - 1)]
    nlinarith only [mul_le_mul_of_nonneg_left hs h0, mul_le_mul_of_nonneg_right hl hx]
  · have haux : 0 ≤ 64*u^6 + 32*u^5 + 128*u^4 + (32 - 34*u)*u^2 + 2*u + 1 := by
      have h32 : 0 ≤ 32 - 34*u := by linarith
      positivity
    have hpoly : den u ^ 2 - 2*u * num u ^ 2 =
        (1 - 2*u) * (64*u^6 + 32*u^5 + 128*u^4 + (32 - 34*u)*u^2 + 2*u + 1) := by
      unfold num den
      ring
    unfold step
    rw [div_pow, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < den u ^ 2)).mpr
    linarith only [hpoly, mul_nonneg (show 0 ≤ 1-2*u by linarith) haux]

def iterate (u : ℝ) : ℕ → ℝ
  | 0 => u
  | n+1 => step (iterate u n)

def success (u : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => success u n ^ 7 * accept (iterate u n)

theorem iterate_bounds {u : ℝ} (hl : 1/4 < u) (hu : u ≤ 1/2) (n : ℕ) :
    u ≤ iterate u n ∧ iterate u n ≤ 1/2 ∧
    1 - 2 * iterate u n ≤ (1 - (u - 1/4) / 5)^n ∧
    0 < success u n ∧ success u n ≤ 1 := by
  induction n with
  | zero => simp only [iterate, success, pow_zero]; exact ⟨le_rfl, hu, by linarith, by norm_num, le_rfl⟩
  | succ n ih =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih
    have hb := step_bounds (hl.le.trans h₁) h₂
    have hx : 0 ≤ 1 - 2 * iterate u n := by linarith
    have hq : 0 ≤ 1 - (u - 1/4) / 5 := by linarith
    have ha : 0 < accept (iterate u n) := div_pos (den_pos _) (by norm_num)
    have ha' : accept (iterate u n) ≤ 1 := by unfold accept den; nlinarith
    rw [iterate, success, pow_succ]
    refine ⟨?_, hb.2, ?_, by positivity, ?_⟩
    · linarith only [hb.1, h₁, mul_nonneg (show 0 ≤ iterate u n - 1/4 by linarith) hx]
    · nlinarith only [hb.1, mul_le_mul_of_nonneg_right h₁ hx,
        mul_le_mul_of_nonneg_right h₃ hq]
    · exact (mul_le_of_le_one_left ha.le (pow_le_one₀ h₄.le h₅)).trans ha'

/-- A finite depth and a finite retry count suffice. Counting every failed
    attempt as an error gives a bound on unconditional output infidelity. -/
theorem finite_preparation {u ε : ℝ} (hl : 1/4 < u) (hu : u ≤ 1/2) (he : 0 < ε) :
    ∃ n r : ℕ, err (iterate u n) + (1 - success u n)^r < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one he (show 1 - (u - 1/4) / 5 < 1 by linarith)
  obtain ⟨h₁, h₂, h₃, h₄, _⟩ := iterate_bounds hl hu n
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (half_pos he) (show 1 - success u n < 1 by linarith)
  have hnn : 0 ≤ 2 * iterate u n := by linarith
  have hroot : 2 * iterate u n ≤ √(2 * iterate u n) := by
    apply (sq_le_sq₀ hnn (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hnn]
    nlinarith
  refine ⟨n, r, ?_⟩
  unfold err
  linarith



/-- With leaf success p, a complete depth-n attempt has probability
    p^(7^n) times the conditional success computed above. -/
theorem finite_with_leaves {u p ε : ℝ} (hl : 1/4 < u) (hu : u ≤ 1/2)
    (hp : 0 < p) (hp1 : p ≤ 1) (he : 0 < ε) :
    ∃ n r : ℕ, 0 < r ∧
      err (iterate u n) + (1 - p ^ (7^n : ℕ) * success u n)^r < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one he (show 1 - (u - 1/4) / 5 < 1 by linarith)
  obtain ⟨h₁, _, h₃, h₄, h₅⟩ := iterate_bounds hl hu n
  let a := p ^ (7^n : ℕ) * success u n
  have ha : 0 < a := mul_pos (pow_pos hp _) h₄
  have ha' : a ≤ 1 :=
    (mul_le_of_le_one_left h₄.le (pow_le_one₀ hp.le hp1)).trans h₅
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (half_pos he) (show 1 - a < 1 by linarith)
  have hr' : (1 - a)^(r+1) < ε/2 := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr ha') _) (by linarith)).trans_lt hr
  have hnn : 0 ≤ 2 * iterate u n := by linarith
  have hroot : 2 * iterate u n ≤ √(2 * iterate u n) := by
    apply (sq_le_sq₀ hnn (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hnn]
    nlinarith [((iterate_bounds hl hu n).2.1)]
  refine ⟨n, r+1, Nat.succ_pos _, ?_⟩
  change (1 - √(2 * iterate u n)) / 2 + (1-a)^(r+1) < ε
  linarith

end RankTransfer.Steane

