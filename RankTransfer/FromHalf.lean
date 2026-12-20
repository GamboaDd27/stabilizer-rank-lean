module

public import RankTransfer.FiniteTransfer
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

def tolerance (g : ℝ) := ((2 : ℝ) ^ (g / 4) - 1) ^ 2

private theorem root_margin (hg : 0 < g) : 0 < (2 : ℝ) ^ (g / 4) - 1 :=
  sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by positivity))

private theorem factor_lower (hg : 0 < g) {p : ℝ} (hp : 0 ≤ p) (he : p ≤ tolerance g) :
    (2 : ℝ) ^ (g / 2) ≤ 2 ^ g / (1 + 2 * √(p * (1 - p))) := by
  have hs : √(p * (1 - p)) ≤ (2 : ℝ) ^ (g / 4) - 1 :=
    Real.sqrt_le_iff.mpr ⟨(root_margin hg).le,
      (mul_le_of_le_one_right hp (by linarith)).trans he⟩
  have h₂ : (2 : ℝ) ^ (g / 2) = (2 ^ (g / 4 : ℝ)) ^ 2 := by
    rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (2 : ℝ) ^ (g / 2) * 2 ^ (g / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [h₂]
      nlinarith [sq_nonneg ((2 : ℝ) ^ (g / 4) - 1)]
    _ = _ := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_halves]

private theorem uniform_of_product {p : Fin k → ℝ} (hg : 0 < g)
    (hp : ∀ i, 0 ≤ p i) (he : ∀ i, p i ≤ tolerance g)
    (h : (1 - δ ^ 2) / 5 * (∏ i, (2 : ℝ) ^ g / (1 + 2 * √(p i * (1 - p i)))) ≤ (r : ℝ)) :
    (1 - δ ^ 2) * (2 : ℝ) ^ (g / 2 * k) ≤ 5 * r := by
  by_cases hd : 0 ≤ 1 - δ ^ 2
  · have hprod := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun _ _ => by positivity) (fun i _ => factor_lower hg (hp i) (he i))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)] at hprod
    have hb := (mul_le_mul_of_nonneg_left hprod (div_nonneg hd (by norm_num : (0:ℝ) ≤ 5))).trans h
    linarith
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hd) (by positivity)).trans (by positivity)

/-- Proposition 5, second assertion, on the same arbitrary input register. -/
theorem finite_transfer_uniform {Y : Type} [Fintype Y] {p : Fin k → ℝ}
    {x : Q d} (D : Instrument (Ray d) (tRays k) Y)
    (hg : 0 < g) (hk : (2 : ℝ) ^ (g * k) ≤ (halfRank k : ℝ)) (hx : ‖x‖ = 1)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (law : ∀ a, (∑ y, ‖D.op y x a‖ ^ 2) = ∏ i, if a i then p i else 1 - p i)
    (he : ∀ i, p i ≤ tolerance g) (hd : 0 ≤ δ) :
    (1 - δ ^ 2) / 5 * (2 : ℝ) ^ (g / 2 * k) ≤ (chi (Ray d) δ x : ℝ) := by
  have h := uniform_of_product hg (fun i => (hp i).1) he (finite_transfer D hk hx hp law hd)
  linarith

variable {A Y : Type} [Fintype A] [Fintype Y] [DecidableEq A]

/-- The uniform small-error consequence of Proposition 5. -/
theorem blocks_from_half (hg : 0 < g) (hk : (2 : ℝ) ^ (g * k) ≤ (halfRank k : ℝ))
    {M : Fin k → Y → Bool → A → ℂ} {u : Fin k → Ket A}
    {S : Ket (Words k A) → Prop}
    (ht : ∀ i, IsTP (M i)) (hu : ∀ i, ‖u i‖ = 1)
    (he : ∀ i, prob (M i) (u i) true ≤ tolerance g)
    (hf : ParallelFree M S (tRays k)) (ha : Approx S r δ (tensor u)) :
    (1 - δ ^ 2) * (2 : ℝ) ^ (g/2 * k) ≤ 5 * r :=
  uniform_of_product hg (fun _ => prob_nonneg _ _ _) he (parallel_transfer hk ht hu hf ha)

theorem eventually_five {c : ℝ} (hc : 0 < c) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, (5 : ℝ) ≤ 2 ^ (c * m) := by
  have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_ge (5 / (Real.log 2 * c))
  refine ⟨n, fun m hm => ?_⟩
  have h := (div_le_iff₀ (mul_pos hl hc)).mp (hn.trans (Nat.cast_le.mpr hm))
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  apply le_trans _ (Real.add_one_le_exp _)
  linarith

theorem tolerance_pos (hg : 0 < g) : 0 < tolerance g := pow_pos (root_margin hg) 2

/-- The forward implication uses only fixed-error T hardness, the structural
laws and the operational specification. No assumed exponential fidelity. -/
theorem all_of_half (laws : Laws Ray) (drop : ∀ d, SliceClosed (blocks d))
    (realize : ∀ d, SteaneImplementation d) (hard : THard) : AllHard := by
  obtain ⟨g, hg, k₀, hK⟩ := hard
  intro d hd x hx hns
  obtain ⟨B, hB, Y, M, tp, free, bound⟩ :=
    finite_instrument hd laws (realize d) x hx hns (tolerance_pos hg)
  let c : ℝ := g / (8 * B)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨n₀, h₀⟩ := eventually_five hc
  refine ⟨c, hc, max (max B (k₀ * B)) n₀, ?_⟩
  intro m hm δ hdδ hlt
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hm
  obtain ⟨hmB, hkm⟩ := max_le_iff.mp h₁
  let k := m / B
  have hk : k₀ ≤ k := (Nat.le_div_iff_mul_le hB).mpr hkm
  let t := chi (blocks d m) δ (copies m x)
  have ha₁ : Approx (blocks d m) t δ (copies m x) :=
    chi_attained (blocks_basis _) hdδ _
  have hlen : k * B + m % B = m := by
    unfold k
    rw [Nat.mul_comm, Nat.div_add_mod]
  have ha₂ : Approx (blocks d (k * B + m % B)) t δ
      (copies (k * B + m % B) x) := by rw [hlen]; exact ha₁
  have hbound := blocks_from_half hg (hK k hk) (fun _ => tp)
    (fun _ => copies_unit hx B) (fun _ => bound.le) (free k)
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
