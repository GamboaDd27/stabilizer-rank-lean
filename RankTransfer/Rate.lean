module

public import RankTransfer.Tensor

/-!
The output is expressed in the orthonormal basis indexed by bit strings a,
whose physical vectors are Z^a |T⟩^⊗k. Thus Pauli Z acts by an XOR permutation.
We use only the overlap estimate at the all-false coordinate.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace
open Real
namespace RankTransfer
variable {k r : ℕ}

def seedWeight (k : ℕ) : ℝ := (2 : ℝ) ^ ((3403 / 1000000 : ℝ) * k)
def gain (k : ℕ) : ℝ := (2 : ℝ) ^ ((3 / 1000 : ℝ) * k)
def zeroWord (k : ℕ) : Bits k := fun _ => false

theorem seed_pos (k : ℕ) : 0 < seedWeight k := by unfold seedWeight; positivity
theorem gain_pos (k : ℕ) : 0 < gain k := by unfold gain; positivity

def toggle (a : Bits k) : Bits k ≃ Bits k where
  toFun b i := (a i) ^^ (b i)
  invFun b i := (a i) ^^ (b i)
  left_inv b := by funext i; simp
  right_inv b := by funext i; simp

def permute {A B : Type} (e : B ≃ A) : Ket A →ₗ[ℂ] Ket B where
  toFun v := WithLp.toLp 2 fun b => v (e b)
  map_add' _ _ := by apply PiLp.ext; intro; rfl
  map_smul' _ _ := by apply PiLp.ext; intro; rfl

theorem permute_sq {A B : Type} [Fintype A] [Fintype B] (e : B ≃ A) (v : Ket A) :
    ‖permute e v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact e.sum_comp (fun a => ‖v a‖ ^ 2)

def ZClosed (T : Ket (Bits k) → Prop) : Prop :=
  ∀ a w, T w → T (permute (toggle a) w)

def Seed (T : Ket (Bits k) → Prop) : Prop :=
  ∀ (r : ℕ) (w : Ket (Bits k)), RankLE T r w →
    ‖w (zeroWord k)‖ ^ 2 * seedWeight k ≤ (r : ℝ) * ‖w‖ ^ 2

theorem basis_coeff {X : Type} [Fintype X] (a : X) (v : Ket X) :
    ⟪EuclideanSpace.basisFun X ℂ a, v⟫_ℂ = v a := by
  rw [← OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_repr]

theorem Seed.orbit {T : Ket (Bits k) → Prop} (hs : Seed T) (hz : ZClosed T)
    (a : Bits k) (w : Ket (Bits k)) (hw : RankLE T r w) :
    ‖⟪EuclideanSpace.basisFun (Bits k) ℂ a, w⟫_ℂ‖ ^ 2 ≤
      (r : ℝ) * (seedWeight k)⁻¹ * ‖w‖ ^ 2 := by
  have h := hs r _ (hw.map (permute (toggle a)) (hz a))
  rw [permute_sq] at h
  have he : permute (toggle a) w (zeroWord k) = w a := by
    change w (toggle a (zeroWord k)) = w a
    have : toggle a (zeroWord k) = a := by funext i; simp [toggle, zeroWord]
    rw [this]
  rw [he] at h
  rw [basis_coeff, mul_right_comm, ← div_eq_mul_inv]
  exact (le_div_iff₀ (seed_pos k)).mpr h

/-- The only numerical estimate required for an explicit positive exponent. -/
theorem rate_budget (k : ℕ) :
    ((10001 / 10000 : ℝ) ^ k) ^ 2 * gain k ≤
    seedWeight k := by
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have hbase : (10001 / 10000 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (403 / 1000000 : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact le_trans (by linarith) (Real.add_one_le_exp _)
  have hmul := mul_le_mul_of_nonneg_right hbase
    (show (0 : ℝ) ≤ 2 ^ (3 / 1000 : ℝ) by positivity)
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (403 / 1000000 + 3 / 1000 : ℝ) = 3403 / 1000000 by norm_num] at hmul
  unfold gain seedWeight
  rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), sq, ← mul_pow, ← mul_pow, ← sq]
  exact pow_le_pow_left₀ (by positivity) hmul k

variable {A Y : Type} [Fintype A] [Fintype Y] [DecidableEq A]

theorem small_loss {M : Y → Bool → A → ℂ} {u : Ket A} (ht : IsTP M)
    (hu : ‖u‖ = 1) (he : prob M u true ≤ 1 / 100000000) :
    (∑ z, √(prob M u z)) ≤ 10001 / 10000 := by
  have hsum := prob_total ht hu
  rw [Fintype.sum_bool] at hsum ⊢
  have h₁ : √(prob M u true) ≤ 1 / 10000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; linarith⟩
  have h₂ : √(prob M u false) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [prob_nonneg M u true]⟩
  linarith

/-- Branchwise preservation must include entangled stabilizers across the blocks. -/
def ParallelFree (M : Fin k → Y → Bool → A → ℂ)
    (S : Ket (Words k A) → Prop) (T : Ket (Bits k) → Prop) : Prop :=
  ∀ y s, S s → T (act (parallel M y) s)

theorem independent_blocks {M : Fin k → Y → Bool → A → ℂ} {u : Fin k → Ket A}
    {S : Ket (Words k A) → Prop} {T : Ket (Bits k) → Prop} {δ : ℝ}
    (ht : ∀ i, IsTP (M i)) (hu : ∀ i, ‖u i‖ = 1)
    (he : ∀ i, prob (M i) (u i) true ≤ 1 / 100000000)
    (hf : ParallelFree M S T) (hz : ZClosed T) (hs : Seed T)
    (ha : Approx S r δ (tensor u)) :
    (1 - δ ^ 2) * gain k ≤ (r : ℝ) := by
  let D : Instrument S T (Words k Y) :=
    ⟨fun y => act (parallel M y), (parallel_tp M ht).complete, hf⟩
  let b := EuclideanSpace.basisFun (Bits k) ℂ
  have h := D.whole b (tensor_unit hu) (inv_nonneg.mpr (seed_pos k).le)
    (hs.orbit hz) ha
  have hamb (a : Bits k) : ‖D.amp (b a) (tensor u)‖ =
      √(prob (parallel M) (tensor u) a) := by
    rw [← Real.sqrt_sq (norm_nonneg _), Instrument.amp_sq]
    simp only [b, basis_coeff]
    rfl
  simp_rw [hamb] at h
  rw [root_factor] at h
  let L := ∏ i, ∑ z, √(prob (M i) (u i) z)
  have hL : L ≤ (10001 / 10000 : ℝ) ^ k := by
    have hh : L ≤ ∏ _i : Fin k, (10001 / 10000 : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
        (fun i _ => small_loss (ht i) (hu i) (he i))
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hh
  have hL0 : 0 ≤ L := Finset.prod_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hbudget : L ^ 2 * gain k ≤ seedWeight k := by
    have hb := rate_budget k
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hL0 hL 2) (gain_pos k).le).trans hb
  calc
    _ ≤ ((r : ℝ) * (seedWeight k)⁻¹ * L ^ 2) * gain k :=
      mul_le_mul_of_nonneg_right h (gain_pos k).le
    _ = (r : ℝ) * ((L ^ 2 * gain k) / seedWeight k) := by ring
    _ ≤ (r : ℝ) := mul_le_of_le_one_right (by positivity)
      ((div_le_one (seed_pos k)).mpr hbudget)

end RankTransfer

