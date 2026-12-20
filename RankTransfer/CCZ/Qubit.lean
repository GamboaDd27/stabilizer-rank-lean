module

public import RankTransfer.CCZ.General
public import RankTransfer.QubitGap

/-!
The eight-copy concentration theorem for normalized pure qubits.
A nearest stabilizer gives the zero-probability criterion in both directions.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace RankTransfer.Qubits.Concentrate
open Pauli Distill Products Concentration Parity

theorem single_norm (x : Q 1) : ‖single x‖ = ‖x‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (permute_sq (Equiv.funUnique (Fin 1) Bool).symm x)

theorem gap_pos_iff {d : ℕ} {x : Q d} (hx : ‖x‖ = 1) :
    0 < gap x ↔ ¬ Ray d x := by
  constructor
  · intro hg h
    have e := gap_le hx ⟨x,h,hx⟩
    simp [inner_self_eq_norm_sq_to_K, hx] at e
    exact hg.not_ge e
  · intro hn
    apply lt_of_le_of_ne (gap_bounds hx).1
    intro he
    obtain ⟨B,hB,hb⟩ := nearest_basis x
    let y := B (zeroWord d)
    have hy : ‖y‖ = 1 := B.norm_eq_one _
    have ha : ‖⟪y,x⟫_ℂ‖^2 = 1 := hb.trans (by rw [← he, sub_zero])
    have hz : ‖⟪y,x⟫_ℂ • y - x‖^2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hy, hx, mul_one, ha, inner_smul_left,
        ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ha]
      norm_num
    have e := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
    exact hn (e ▸ (show Ray d (⟪y,x⟫_ℂ • y) from Ray.scale _ (hB _)))

theorem positive_iff {v : Ket Bool} (hv : ‖v‖ = 1) :
    0 < probability v ↔ ¬ Ray 1 (liftOne v) := by
  have hu : ‖liftOne v‖ = 1 := (single_norm _).symm.trans hv
  have eq : gap (liftOne v) = (1 - peak v) / 2 := qubit_gap hu
  have hp : peak v ≤ 1 := by linarith [(gap_bounds hu).1]
  rw [← gap_pos_iff hu, eq, product_probability hv]
  unfold peak at hp ⊢
  simp only [max_le_iff] at hp
  have h (x : ℝ) (hx : |x| ≤ 1) : 0 ≤ 1 - x^2 :=
    sub_nonneg.mpr (by nlinarith [sq_abs x, abs_nonneg x])
  have e (x : ℝ) : 0 < 1 - x^2 ↔ |x| < 1 := by
    rw [sub_pos, ← sq_abs]
    simp
  have mp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 < a*b ↔ 0 < a ∧ 0 < b := by
    rw [mul_pos_iff]; simp [ha.not_gt, hb.not_gt]
  rw [mp (mul_nonneg (h _ hp.1) (h _ hp.2.1)) (h _ hp.2.2),
    mp (h _ hp.1) (h _ hp.2.1), e, e, e, div_pos_iff_of_pos_right (by norm_num),
    sub_pos, max_lt_iff, max_lt_iff, and_assoc]

theorem probability_le (v : Ket Bool) : ‖v‖ = 1 → probability v ≤ 1 := by
  intro hv
  rw [probability_eq hv, success8]
  linarith [show 0 ≤ (bloch v).x^6 by positivity, show 0 ≤ (bloch v).y^6 by positivity,
    show 0 ≤ (bloch v).z^6 by positivity]

theorem probability_nonneg (v : Ket Bool) : 0 ≤ probability v :=
  Finset.sum_nonneg fun _ _ => by split <;> positivity

end RankTransfer.Qubits.Concentrate

namespace RankTransfer.Concentration
open Pauli Qubits Qubits.Distill Qubits.Concentrate Qubits.Parity

theorem qubit_trials {x : Q 1} (hx : ‖x‖ = 1) (n : ℕ) :
    Nonempty (Runs (blocks 1) (blocks 3) x ccz 8 n
      (success8 (bloch (single x)).x (bloch (single x)).y (bloch (single x)).z)) := by
  have hv := (single_norm x).trans hx
  exact trial.repetitions x ccz hv (probability_eq hv) (fun y hy => ⟨_,exact_output _ y hy⟩) n

end RankTransfer.Concentration
