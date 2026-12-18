module

public import RankTransfer.Reflections
public import RankTransfer.Assembly

/-!
A reduction with an arbitrary positive exponent. No geometric theorem is
used in this file. halfRank is defined in computational coordinates.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace RankTransfer.Qubits
open Real Pauli Steane
variable {k d r : ℕ} {g δ : ℝ}

/-- Exponential rank at a single fixed accuracy on the T state. -/
def THard : Prop :=
  ∃ g : ℝ, 0 < g ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, (2 : ℝ) ^ (g * k) ≤ (halfRank k : ℝ)

/-- Exponential rank for all pure non-stabilizers on a fixed finite register. -/
def AllHard : Prop :=
  ∀ d : ℕ, 0 < d → ∀ x : Q d, ‖x‖ = 1 → ¬ Ray d x →
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      (1 - δ^2) * (2 : ℝ) ^ (c * m) ≤ (chi (blocks d m) δ (copies m x) : ℝ)

private theorem shift_overlap (hk : (2 : ℝ) ^ (g * k) ≤ (halfRank k : ℝ))
    (a : Bits k) (w : Q k) (hw : RankLE (tRays k) r w) :
    ‖⟪EuclideanSpace.basisFun (Bits k) ℂ a, w⟫_ℂ‖ ^ 2 ≤
      (r : ℝ) * (5 / 2 ^ (g * k)) * ‖w‖ ^ 2 := by
  have h := overlap_from_half _ (hw.map _ (t_closed k a))
  rw [permute_sq] at h
  have he : permute (toggle a) w (zeroWord k) = w a := by
    change w (toggle a (zeroWord k)) = w a
    rw [show toggle a (zeroWord k) = a by funext i; simp [toggle, zeroWord]]
  rw [he] at h
  rw [basis_coeff, show (r : ℝ) * (5 / 2 ^ (g * k)) * ‖w‖ ^ 2 =
      5 * r * ‖w‖ ^ 2 / 2 ^ (g * k) by ring]
  exact (le_div_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left hk (sq_nonneg _)).trans h)

def tolerance (g : ℝ) := ((2 : ℝ) ^ (g / 4) - 1) ^ 2

private theorem root_margin (hg : 0 < g) : 0 < (2 : ℝ) ^ (g / 4) - 1 :=
  sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by positivity))

variable {A Y : Type} [Fintype A] [Fintype Y] [DecidableEq A]

theorem blocks_from_half (hg : 0 < g) (hk : (2 : ℝ) ^ (g * k) ≤ (halfRank k : ℝ))
    {M : Fin k → Y → Bool → A → ℂ} {u : Fin k → Ket A}
    {S : Ket (Words k A) → Prop}
    (ht : ∀ i, IsTP (M i)) (hu : ∀ i, ‖u i‖ = 1)
    (he : ∀ i, prob (M i) (u i) true ≤ tolerance g)
    (hf : ParallelFree M S (tRays k)) (ha : Approx S r δ (tensor u)) :
    (1 - δ ^ 2) * (2 : ℝ) ^ (g/2 * k) ≤ 5 * r := by
  let D : Instrument S (tRays k) (Words k Y) :=
    ⟨fun y => act (parallel M y), (parallel_tp M ht).complete, hf⟩
  let b := EuclideanSpace.basisFun (Bits k) ℂ
  have h := D.whole b (tensor_unit hu) (show 0 ≤ (5 : ℝ)/2^(g * k) by positivity)
    (shift_overlap hk) ha
  have hamb (a : Bits k) : ‖D.amp (b a) (tensor u)‖ =
      √(prob (parallel M) (tensor u) a) := by
    rw [← Real.sqrt_sq (norm_nonneg _), Instrument.amp_sq]
    simp only [b, basis_coeff]
    rfl
  simp_rw [hamb] at h
  rw [root_factor] at h
  let L := ∏ i, ∑ z, √(prob (M i) (u i) z)
  have hL : L ≤ (2 : ℝ) ^ (g / 4 * k) := by
    rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    have hh : L ≤ ∏ _i : Fin k, (2 : ℝ) ^ (g/4) := by
      refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ =>
        Real.sqrt_nonneg _) (fun i _ => ?_)
      have hsum := prob_total (ht i) (hu i)
      rw [Fintype.sum_bool] at hsum ⊢
      have h₁ := Real.sqrt_le_iff.mpr ⟨(root_margin hg).le, he i⟩
      have h₂ : √(prob (M i) (u i) false) ≤ 1 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [prob_nonneg (M i) (u i) true]⟩
      linarith
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hh
  have hL0 : 0 ≤ L := Finset.prod_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hbudget : L ^ 2 * 2 ^ (g/2 * k) ≤ (2 : ℝ) ^ (g*k) := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL0 hL 2)
      (show (0 : ℝ) ≤ 2 ^ (g/2 * k) by positivity)).trans
    rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show g/4 * k + g/4 * k + g/2 * k = g*k by ring]
  calc
    _ ≤ ((r : ℝ) * (5 / 2 ^ (g*k)) * L ^ 2) * 2 ^ (g/2*k) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = 5 * r * ((L ^ 2 * 2 ^ (g/2*k)) / 2 ^ (g*k)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hbudget)

theorem eventually_five {c : ℝ} (hc : 0 < c) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, (5 : ℝ) ≤ 2 ^ (c * m) := by
  have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_ge (5 / (Real.log 2 * c))
  refine ⟨n, fun m hm => ?_⟩
  have h := (div_le_iff₀ (mul_pos hl hc)).mp (hn.trans (Nat.cast_le.mpr hm))
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  apply le_trans _ (Real.add_one_le_exp _)
  linarith

/-- The forward implication uses only fixed-error T hardness, the structural
laws and the operational specification. No assumed exponential fidelity. -/
theorem all_of_half (laws : Laws Ray) (drop : ∀ d, SliceClosed (blocks d))
    (realize : ∀ d, SteaneImplementation d) (hard : THard) : AllHard := by
  obtain ⟨g, hg, k₀, hK⟩ := hard
  intro d hd x hx hns
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨w, path, hw, hwR⟩ := Pauli.reduce laws d x hns
    obtain ⟨a, b, z, p, hb, hba, hz, hu, ha, hp, hp1, factory⟩ :=
      realize (d+1) x hx w path hw hwR
    have he : 0 < 1 - a := by linarith
    obtain ⟨hl, hmid, hh⟩ := uniform_gap he (show a ≤ 1 - (1 - a) by linarith) hb hba hz hu
    have htol : 0 < tolerance g := pow_pos (root_margin hg) 2
    obtain ⟨n, r, hr, herror⟩ := finite_with_leaves (hl.trans_le hmid) hh hp hp1 htol
    obtain ⟨Y, M, tp, free, bound⟩ := factory n r hr
    let B := r * 7^n
    have hB : 0 < B := by unfold B; positivity
    let c : ℝ := g / (8 * B)
    have hc : 0 < c := by unfold c; positivity
    obtain ⟨n₀, h₀⟩ := eventually_five hc
    refine ⟨c, hc, max (max B (k₀ * B)) n₀, ?_⟩
    intro m hm δ hdδ hlt
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp hm
    obtain ⟨hmB, hkm⟩ := max_le_iff.mp h₁
    let k := m / B
    have hk : k₀ ≤ k := (Nat.le_div_iff_mul_le hB).mpr hkm
    let t := chi (blocks (d+1) m) δ (copies m x)
    have ha₁ : Approx (blocks (d+1) m) t δ (copies m x) :=
      chi_attained (blocks_basis _) hdδ _
    have hlen : k * B + m % B = m := by
      unfold k
      rw [Nat.mul_comm, Nat.div_add_mod]
    have ha₂ : Approx (blocks (d+1) (k * B + m % B)) t δ
        (copies (k * B + m % B) x) := by rw [hlen]; exact ha₁
    have hbound := blocks_from_half hg (hK k hk) (fun _ => tp)
      (fun _ => copies_unit hx B) (fun _ => bound.trans herror.le) (free k)
      (ha₂.discard (drop _) hx).group
    have hfloor : m ≤ 2 * B * k := by
      have h₃ := Nat.mod_lt m hB
      have h₄ := Nat.le_mul_of_pos_right B (Nat.div_pos hmB hB)
      unfold k at *
      rw [Nat.mul_comm (m / B)] at hlen
      rw [mul_assoc]
      omega
    have he' : c*m + c*m ≤ g/2 * k := by
      have hreal : (m : ℝ) ≤ 2 * B * (k : ℝ) := by exact_mod_cast hfloor
      unfold c
      field_simp
      linarith
    have hnon : 0 ≤ 1 - δ ^ 2 := by nlinarith
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 5 by norm_num)
    calc
      _ ≤ (2:ℝ) ^ (c*m) * ((1-δ^2) * 2 ^ (c*m)) :=
        mul_le_mul_of_nonneg_right (h₀ m h₂) (by positivity)
      _ = (1-δ^2) * 2 ^ (c*m + c*m) := by
        rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he') hnon).trans hbound

end RankTransfer.Qubits
