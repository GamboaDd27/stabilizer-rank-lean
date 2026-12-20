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

/-- Quantitative form with one constant for all inputs and success counts. -/
theorem catalytic_rate (hard : THard) :
    ∃ g C : ℝ, 0 < g ∧ 1 ≤ C ∧
      ∀ (d : ℕ), 0 < d → ∀ x : Q d, ‖x‖ = 1 → ¬ Ray d x →
      ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ m : ℕ, ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
        (1 - δ^2) * (1 - p * (1 - (2 : ℝ)^(-2*g)))⁻¹ ^ (m / 8) ≤
          C * (chi (blocks d m) δ (copies m x) : ℝ) := by
  obtain ⟨g,C,hg,hC,hf⟩ := Catalysis.of_hard hard
  refine ⟨g,C,hg,hC,fun d hd x hx hn => ?_⟩
  obtain ⟨p,v,_,_,_,_,hp,hp₁,h⟩ := block_trials hd hx hn
  refine ⟨_,hp,hp₁,fun m δ hδ hlt => ?_⟩
  obtain ⟨D⟩ := h (m/8)
  exact rank_bound_with_loss D hf hC hx ccz_unit (by positivity) hp.le hp₁
    (slice_blocks d) (blocks_basis d) hδ hlt

private theorem absorb {B C : ℝ} (hB : 1 < B) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, C * (2 : ℝ)^(c*m) ≤ B^(m/8) := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hb := Real.log_pos hB
  let c := Real.log B / (32 * Real.log 2)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨n,hn⟩ := exists_nat_ge (C/(Real.log 2 * c))
  refine ⟨c,hc,max 8 n,fun m hm => ?_⟩
  obtain ⟨hm₈,hmn⟩ := max_le_iff.mp hm
  have he : C ≤ (2 : ℝ)^(c*m) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    have h := (div_le_iff₀ (by positivity : 0 < Real.log 2 * c)).mp
      (hn.trans (Nat.cast_le.mpr hmn))
    exact le_trans (by linarith) (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  have hm' : (m : ℝ) ≤ 16 * ((m / 8 : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ 16 * (m / 8) by omega)
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : 0 < B)]
  apply Real.exp_le_exp.mpr
  unfold c
  field_simp
  linarith [mul_le_mul_of_nonneg_left hm' hb.le]

/-- Second proof of the forward implication in Theorem 1. -/
theorem all_of_half_catalytic (hard : THard) : AllHard := by
  obtain ⟨g,C,hg,hC,hr⟩ := catalytic_rate hard
  intro d hd x hx hn
  obtain ⟨p,hp,hp₁,h⟩ := hr d hd x hx hn
  let q := (2 : ℝ)^(-2*g)
  have hq : 0 < q := by unfold q; positivity
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hB : 1 < (1 - p * (1 - q))⁻¹ := by
    apply (one_lt_inv₀ (show 0 < 1 - p * (1 - q) by nlinarith [mul_pos hp hq])).mpr
    nlinarith [mul_pos hp (sub_pos.mpr hq₁)]
  obtain ⟨c,hc,m₀,hb⟩ := absorb (C := C) hB
  refine ⟨c,hc,m₀,fun m hm δ hδ hlt => ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < C by linarith)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hb m hm) (by nlinarith : 0 ≤ 1 - δ^2)).trans (h m δ hδ hlt)

theorem hardness_equivalence_catalytic : THard ↔ AllHard :=
  ⟨all_of_half_catalytic, half_of_all pauli_laws⟩

end RankTransfer.Qubits
