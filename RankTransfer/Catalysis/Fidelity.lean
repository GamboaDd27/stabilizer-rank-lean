module

public import RankTransfer.Catalysis.Overlap

/-!
The fixed-error exponent g on T states gives a factor 2^(-2g)
per successful CCZ block. A single constant covers the catalyst
and all lengths below the T hardness threshold.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace RankTransfer.Qubits.Catalysis
open Pauli Distill Complex Concentration

open Real

private theorem half_one (k : ℕ) : (1 : ℝ) ≤ halfRank k := by
  suffices 1 ≤ halfRank k by exact_mod_cast this
  by_contra h
  have ha := half_attained k
  rw [show halfRank k = 0 by omega] at ha
  obtain ⟨w,⟨s,_,hs⟩,hw⟩ := ha
  rw [show Set.range s = ∅ by ext; simp, Submodule.span_empty, Submodule.mem_bot] at hs
  rw [hs, sub_zero, magic_norm] at hw
  norm_num at hw

theorem from_exponent {g : ℝ} (hg : 0 < g) {k₀ : ℕ}
    (hk : ∀ k ≥ k₀, (2 : ℝ) ^ (g*k) ≤ (halfRank k : ℝ)) :
    FidelityWithLoss (blocks 3) ccz ((2 : ℝ)^(-2*g)) (10 * 2^(g*k₀)) := by
  have hb : 1 ≤ (2 : ℝ) ^ (g*k₀) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have h (k : ℕ) : (2 : ℝ) ^ (g*k) ≤ 2^(g*k₀) * (halfRank k : ℝ) := by
    rcases le_total k₀ k with he | he
    · exact (hk k he).trans (le_mul_of_one_le_left (by positivity) hb)
    · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) hg.le)).trans
        (le_mul_of_one_le_right (by positivity) (half_one k))
  intro j _ r v hv
  have h₂ : (2:ℝ)^(2*g*j) ≤ 2^(g*k₀) * (halfRank (2*j+1) : ℝ) := by
    apply le_trans _ (h (2*j+1))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast; linarith
  have he : ((2:ℝ)^(-2*g))^j = ((2:ℝ)^(2*g*j))⁻¹ := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show -2*g*j = -(2*g*j) by ring, Real.rpow_neg (by norm_num)]
  rw [he, mul_right_comm _ _ (‖v‖^2), ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans ?_
  rw [← mul_assoc, mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (ccz_from_half hv) (by positivity)).trans_eq (by ring)

theorem of_hard (hard : THard) :
    ∃ g C : ℝ, 0 < g ∧ 1 ≤ C ∧ FidelityWithLoss (blocks 3) ccz ((2 : ℝ)^(-2*g)) C := by
  obtain ⟨g,hg,k,hk⟩ := hard
  exact ⟨g,_,hg,one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_rpow (by norm_num) (by positivity)),from_exponent hg hk⟩

end RankTransfer.Qubits.Catalysis
