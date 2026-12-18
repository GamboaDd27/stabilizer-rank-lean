module

public import RankTransfer.Grouping

/-!
A finite preparation hypothesis and a finite-length fidelity hypothesis imply
the bound for every sufficiently large input length, including nonmultiples of
the block size. Both external inputs and the free-operation laws are explicit.
-/
@[expose] public section
noncomputable section
namespace RankTransfer
open Real

variable {A : Type} [Fintype A] [DecidableEq A] {m b r : ℕ} {δ : ℝ}
  {S : Family A} {T : Family Bool} {x : Ket A}

def chi {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E → Prop) (δ : ℝ) (v : E) : ℕ := sInf {r | Approx U r δ v}

def BasisClosed (S : Family A) : Prop :=
  ∀ m a, S m (EuclideanSpace.basisFun (Words m A) ℂ a)

omit [DecidableEq A] in
theorem chi_attained (hb : BasisClosed S) (hd : 0 ≤ δ) (v : Ket (Words m A)) :
    Approx (S m) (chi (S m) δ v) δ v := by
  classical
  let e := (Fintype.equivFin (Words m A)).symm
  let B := EuclideanSpace.basisFun (Words m A) ℂ
  have hr : RankLE (S m) (Fintype.card (Words m A)) v := by
    refine ⟨B ∘ e, fun i => hb m (e i), ?_⟩
    rw [e.surjective.range_comp, ← B.coe_toBasis, B.toBasis.span_eq]
    exact Submodule.mem_top
  have hex : {r | Approx (S m) r δ v}.Nonempty :=
    ⟨_, v, hr, by simpa using hd⟩
  exact Nat.sInf_mem hex

/-- One fixed circuit, in output T coordinates. The free property requires
    branchwise closure for parallel uses on entangled stabilizers.
    There is no accuracy requirement on a tensor power of its output. -/
structure Preparation (S : Family A) (T : Family Bool) (x : Ket A) (b : ℕ) where
  positive : 0 < b
  outcomes : ℕ
  mat : Fin outcomes → Bool → Words b A → ℂ
  tp : IsTP mat
  error : prob mat (copies b x) true ≤ 1 / 100000000
  free : ∀ k : ℕ, ParallelFree (fun _ : Fin k => mat) (grouped S k b) (T k)

/-- Seed is required only at positive lengths. -/
def SeedFamily (T : Family Bool) : Prop :=
  ∀ k : ℕ, 0 < k → Seed (T k)

/-- Every approximating span, including spans of entangled atoms. -/
theorem finite_rank (P : Preparation S T x b) (hc : SliceClosed S)
    (hz : ∀ k, ZClosed (T k)) (hs : SeedFamily T) (hx : ‖x‖ = 1) (hm : b ≤ m)
    (ha : Approx (S m) r δ (copies m x)) :
    (1 - δ ^ 2) * gain (m / b) ≤ (r : ℝ) := by
  have hlen : m / b * b + m % b = m := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have harr : Approx (S (m / b * b + m % b)) r δ (copies (m / b * b + m % b) x) := by
    rw [hlen]
    exact ha
  have hg := (harr.discard hc hx).group
  exact independent_blocks (fun _ => P.tp) (fun _ => copies_unit hx b)
    (fun _ => P.error) (P.free (m / b)) (hz _) (hs _ (Nat.div_pos hm P.positive)) hg

theorem finite_chi (P : Preparation S T x b) (hc : SliceClosed S)
    (hb : BasisClosed S) (hz : ∀ k, ZClosed (T k)) (hs : SeedFamily T)
    (hx : ‖x‖ = 1) (hm : b ≤ m) (hd : 0 ≤ δ) :
    (1 - δ ^ 2) * gain (m / b) ≤ (chi (S m) δ (copies m x) : ℝ) :=
  finite_rank P hc hz hs hx hm (chi_attained hb hd _)

theorem floor_gain (hb : 0 < b) (hm : b ≤ m) :
    (2 : ℝ) ^ ((3 / (2000 * (b : ℝ))) * m) ≤ gain (m / b) := by
  have hq : 0 < m / b := Nat.div_pos hm hb
  have h₀ : m ≤ 2 * b * (m / b) := by
    have h₁ := Nat.div_add_mod m b
    have h₂ := Nat.mod_lt m hb
    have h₃ := Nat.le_mul_of_pos_right b hq
    rw [mul_assoc]
    omega
  have hreal : (m : ℝ) ≤ 2 * b * ((m / b : ℕ) : ℝ) := by exact_mod_cast h₀
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- The conditional exponential theorem for all errors in [0,1). -/
theorem universal (hc : SliceClosed S) (hb : BasisClosed S)
    (hz : ∀ k, ZClosed (T k)) (hs : SeedFamily T) (hx : ‖x‖ = 1)
    (prep : ∃ b, Nonempty (Preparation S T x b)) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      (1 - δ ^ 2) * (2 : ℝ) ^ (c * m) ≤ (chi (S m) δ (copies m x) : ℝ) := by
  obtain ⟨b, ⟨P⟩⟩ := prep
  have hp := P.positive
  refine ⟨3 / (2000 * (b : ℝ)), by positivity, b, ?_⟩
  intro m hm δ hd hlt
  have hnonneg : 0 ≤ 1 - δ ^ 2 := by nlinarith
  exact (mul_le_mul_of_nonneg_left (floor_gain hp hm) hnonneg).trans
    (finite_chi P hc hb hz hs hx hm hd)

/-- Exponential lower bound even at exponentially small distance from error one.
    The exponent must be reduced to pay for the vanishing fidelity prefactor. -/
theorem near_one (hc : SliceClosed S) (hb : BasisClosed S)
    (hz : ∀ k, ZClosed (T k)) (hs : SeedFamily T) (hx : ‖x‖ = 1)
    (prep : ∃ b, Nonempty (Preparation S T x b)) :
    ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ δ : ℝ, 0 ≤ δ →
      δ ≤ 1 - Real.exp (-α * m) →
      (2 : ℝ) ^ (c * m) ≤ (chi (S m) δ (copies m x) : ℝ) := by
  obtain ⟨c, hpos, m₀, h⟩ := universal hc hb hz hs hx prep
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c/2, Real.log 2 * (c/2), by positivity, by positivity, m₀, ?_⟩
  intro m hm δ hd he
  have hlt : δ < 1 := by linarith [Real.exp_pos (-(Real.log 2 * (c/2)) * m)]
  have hfac : (2 : ℝ) ^ (-(c/2 * m)) ≤ 1 - δ ^ 2 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      show Real.log 2 * -(c/2 * m) = -(Real.log 2 * (c/2)) * m by ring]
    nlinarith
  have hpow := mul_le_mul_of_nonneg_right hfac
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (c * m)).le
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    show -(c/2 * m) + c * m = c/2 * m by ring] at hpow
  exact hpow.trans (h m hm δ hd hlt)

end RankTransfer

