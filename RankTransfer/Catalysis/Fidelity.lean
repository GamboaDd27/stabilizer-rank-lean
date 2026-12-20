module

public import RankTransfer.Catalysis.Overlap
public import RankTransfer.TensorPower

/-!
The fixed-error exponent g on T states gives a factor 2^(-2g)
per successful CCZ block. A single constant covers the catalyst
and all lengths below the T hardness threshold. Tensor powering
then removes that constant at every positive length.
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

private theorem half_all_lengths {g : ℝ} (hg : 0 < g) {k₀ : ℕ}
    (hk : ∀ k ≥ k₀, (2 : ℝ) ^ (g*k) ≤ (halfRank k : ℝ)) (k : ℕ) :
    (2 : ℝ) ^ (g*k) ≤ 2^(g*k₀) * (halfRank k : ℝ) := by
  have hb : 1 ≤ (2 : ℝ) ^ (g*k₀) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  rcases le_total k₀ k with he | he
  · exact (hk k he).trans (le_mul_of_one_le_left (by positivity) hb)
  · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) hg.le)).trans
      (le_mul_of_one_le_right (by positivity) (half_one k))

/-- Eventual fixed-error hardness yields the same overlap exponent at every length. -/
theorem t_from_exponent {g : ℝ} (hg : 0 < g) {k₀ : ℕ}
    (hk : ∀ k ≥ k₀, (2 : ℝ) ^ (g*k) ≤ (halfRank k : ℝ)) :
    Fidelity Ray magic ((2 : ℝ)^(-g)) := by
  have hC : 1 ≤ 5 * (2 : ℝ)^(g*k₀) := one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_rpow (by norm_num) (by positivity))
  refine FidelityWithLoss.remove_loss ?_ hC (by positivity)
    (fun n _ => Clifford.product_blocks n)
  intro k _ r v hv
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_pow,
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    mul_right_comm _ _ (‖v‖^2), ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_left (half_all_lengths hg hk k) (sq_nonneg _)).trans ?_
  rw [← mul_assoc, mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (computational_half hv) (by positivity)).trans_eq (by ring)

/-- A T overlap factor q gives the CCZ factor q² without a prefactor. -/
theorem ccz_of_t {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hf : Fidelity Ray magic q) :
    Fidelity (blocks 3) ccz (q^2) :=
  (ccz_of_t_with_loss hq hq₁ hf).remove_loss (by norm_num) (sq_nonneg _) (fun _ _ => tensor_blocks)

/-- Quantitative Section 7.2 transfer with no constant loss, even for j = 1. -/
theorem ccz_from_exponent {g : ℝ} (hg : 0 < g) {k₀ : ℕ}
    (hk : ∀ k ≥ k₀, (2 : ℝ) ^ (g*k) ≤ (halfRank k : ℝ)) :
    Fidelity (blocks 3) ccz ((2 : ℝ)^(-2*g)) := by
  rw [show -2*g = -g + -g by ring, Real.rpow_add (by norm_num : (0:ℝ) < 2), ← sq]
  exact ccz_of_t (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)) (t_from_exponent hg hk)

theorem from_exponent {g : ℝ} (hg : 0 < g) {k₀ : ℕ}
    (hk : ∀ k ≥ k₀, (2 : ℝ) ^ (g*k) ≤ (halfRank k : ℝ)) :
    FidelityWithLoss (blocks 3) ccz ((2 : ℝ)^(-2*g)) (10 * 2^(g*k₀)) := by
  have hC : 1 ≤ 10 * (2 : ℝ)^(g*k₀) := one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_rpow (by norm_num) (by positivity))
  intro j hj r v hv
  refine (ccz_from_exponent hg hk j hj r v hv).trans ?_
  gcongr
  exact le_mul_of_one_le_left (by positivity) hC

theorem of_hard (hard : THard) :
    ∃ g C : ℝ, 0 < g ∧ 1 ≤ C ∧ FidelityWithLoss (blocks 3) ccz ((2 : ℝ)^(-2*g)) C := by
  obtain ⟨g,hg,k,hk⟩ := hard
  exact ⟨g,_,hg,one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_rpow (by norm_num) (by positivity)),from_exponent hg hk⟩

end RankTransfer.Qubits.Catalysis
