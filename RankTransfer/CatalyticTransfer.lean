module

public import RankTransfer.Catalysis.Fidelity
public import RankTransfer.ExactConcentration

/-!
Section 7.2. An independent route from fixed-error T hardness to
all repeated pure non-stabilizer inputs. Neither the Steane circuit
nor a numerical overlap hypothesis is needed in this proof.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace RankTransfer.Qubits
open Pauli Concentration Real

/-- The exact concentration protocol works with any positive CCZ overlap factor. -/
theorem rate_of_ccz {q : ℝ} (hq : 0 < q) (hf : Fidelity (blocks 3) ccz q)
    (d : ℕ) (hd : 0 < d) (x : Q d) (hx : ‖x‖ = 1) (hn : ¬ Ray d x) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ m : ℕ, ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      (1 - δ^2) * (1 - p * (1 - q))⁻¹ ^ (m / 8) ≤
        (chi (blocks d m) δ (copies m x) : ℝ) := by
  obtain ⟨p,v,_,_,_,_,hp,hp₁,h⟩ := block_trials hd hx hn
  refine ⟨_,hp,hp₁,fun m δ hδ hlt => ?_⟩
  obtain ⟨D⟩ := h (m/8)
  exact rank_bound D hf hx ccz_unit hq hp.le hp₁ (slice_blocks d) (blocks_basis d) hδ hlt

/-- No constant is lost to the catalyst. The exponent is the one supplied by the caller. -/
theorem catalytic_rate_of_exponent {g : ℝ} (hg : 0 < g) {k₀ : ℕ}
    (hk : ∀ k ≥ k₀, (2 : ℝ) ^ (g*k) ≤ (halfRank k : ℝ)) :
    ∀ (d : ℕ), 0 < d → ∀ x : Q d, ‖x‖ = 1 → ¬ Ray d x →
      ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ m : ℕ, ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
        (1 - δ^2) * (1 - p * (1 - (2 : ℝ)^(-2*g)))⁻¹ ^ (m / 8) ≤
          (chi (blocks d m) δ (copies m x) : ℝ) :=
  rate_of_ccz (by positivity) (Catalysis.ccz_from_exponent hg hk)

/-- The original Section 7.2 statement now has a witness with C = 1. -/
theorem catalytic_rate (hard : THard) :
    ∃ g C : ℝ, 0 < g ∧ 1 ≤ C ∧
      ∀ (d : ℕ), 0 < d → ∀ x : Q d, ‖x‖ = 1 → ¬ Ray d x →
      ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ m : ℕ, ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
        (1 - δ^2) * (1 - p * (1 - (2 : ℝ)^(-2*g)))⁻¹ ^ (m / 8) ≤
          C * (chi (blocks d m) δ (copies m x) : ℝ) := by
  obtain ⟨g,hg,_,hk⟩ := hard
  exact ⟨g,1,hg,le_rfl,by simpa only [one_mul] using catalytic_rate_of_exponent hg hk⟩

private theorem floor_growth {B : ℝ} (hB : 1 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 8 ≤ m → (2 : ℝ)^(c*m) ≤ B^(m/8) := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hb := Real.log_pos hB
  refine ⟨Real.log B / (16 * Real.log 2), by positivity, fun m hm => ?_⟩
  have hm' : (m : ℝ) ≤ 16 * ((m / 8 : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ 16 * (m / 8) by omega)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← Real.rpow_natCast,
    Real.rpow_def_of_pos (by linarith : 0 < B)]
  apply Real.exp_le_exp.mpr
  field_simp
  linarith [mul_le_mul_of_nonneg_left hm' hb.le]

/-- Any exponential CCZ overlap bound suffices, with no prescribed numerical exponent. -/
theorem all_of_ccz_overlap {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hf : Fidelity (blocks 3) ccz q) : AllHard := by
  intro d hd x hx hn
  obtain ⟨p,hp,hp₁,h⟩ := rate_of_ccz hq hf d hd x hx hn
  have hB : 1 < (1 - p * (1 - q))⁻¹ := by
    apply (one_lt_inv₀ (show 0 < 1 - p * (1 - q) by nlinarith [mul_pos hp hq])).mpr
    nlinarith [mul_pos hp (sub_pos.mpr hq₁)]
  obtain ⟨c,hc,hb⟩ := floor_growth hB
  refine ⟨c,hc,8,fun m hm δ hδ hlt => ?_⟩
  exact (mul_le_mul_of_nonneg_left (hb m hm) (by nlinarith : 0 ≤ 1 - δ^2)).trans (h m δ hδ hlt)

/-- Second proof of the forward implication in Theorem 1. -/
theorem all_of_half_catalytic (hard : THard) : AllHard := by
  obtain ⟨g,hg,_,hk⟩ := hard
  exact all_of_ccz_overlap (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    (Catalysis.ccz_from_exponent hg hk)

theorem hardness_equivalence_catalytic : THard ↔ AllHard :=
  ⟨all_of_half_catalytic, half_of_all pauli_laws⟩

/-- Characterization by exponential CCZ overlap decay, at any positive exponent. -/
theorem hardness_iff_ccz_overlap :
    THard ↔ ∃ q : ℝ, 0 < q ∧ q < 1 ∧ Fidelity (blocks 3) ccz q := by
  constructor
  · rintro ⟨g,hg,_,hk⟩
    exact ⟨_,by positivity, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith),
      Catalysis.ccz_from_exponent hg hk⟩
  · rintro ⟨q,hq,hq₁,hf⟩
    exact hardness_equivalence_catalytic.mpr (all_of_ccz_overlap hq hq₁ hf)

/-- Characterization by exponential T overlap decay, at any positive exponent. -/
theorem hardness_iff_t_overlap :
    THard ↔ ∃ q : ℝ, 0 < q ∧ q < 1 ∧ Fidelity Ray magic q := by
  constructor
  · rintro ⟨g,hg,_,hk⟩
    exact ⟨_,by positivity, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith),
      Catalysis.t_from_exponent hg hk⟩
  · rintro ⟨q,hq,hq₁,hf⟩
    exact hardness_iff_ccz_overlap.mpr
      ⟨q^2, by positivity, by nlinarith, Catalysis.ccz_of_t hq.le hq₁.le hf⟩

end RankTransfer.Qubits
