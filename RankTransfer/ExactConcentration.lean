module

public import RankTransfer.CCZ.Reduction

/-!
Exact concentration for one pure qubit, and for arbitrary fixed blocks
after the Pauli reduction. The trial data include all failure branches.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace RankTransfer.Concentration
open Pauli Qubits Qubits.Concentrate Qubits.Distill Qubits.Parity

/-- The probability written directly in terms of the input Bloch vector. -/
def qubitSuccess (v : Ket Bool) :=
  success8 (bloch v).x (bloch v).y (bloch v).z

theorem qubit_success_iff {x : Q 1} (hx : ‖x‖ = 1) :
    0 < qubitSuccess (single x) ↔ ¬ Ray 1 x := by
  have hv := (single_norm x).trans hx
  rw [qubitSuccess, ← probability_eq hv, positive_iff hv, lift_single]

theorem qubit_ccz_bound (seed : CCZFidelity) {x : Q 1} (hx : ‖x‖ = 1) (m : ℕ)
    {δ : ℝ} (hd : 0 ≤ δ) (hl : δ < 1) :
    (1 - δ^2) * (1 - qubitSuccess (single x) * (1 - qCCZ))⁻¹ ^ (m / 8) ≤
      (chi (blocks 1 m) δ (copies m x) : ℝ) := by
  obtain ⟨D⟩ := qubit_trials hx (m/8)
  have hv := (single_norm x).trans hx
  rw [← probability_eq hv] at D
  rw [qubitSuccess, ← probability_eq hv]
  exact rank_bound D seed hx ccz_unit (by unfold qCCZ; positivity) (probability_nonneg _)
    (probability_le _ hv) (slice_blocks 1) (blocks_basis 1) hd hl

/-- The same successful path is required on all eight input blocks.
The first probability is the mass of a single reduction. -/
theorem block_trials {d : ℕ} (hd : 0 < d) {x : Q d} (hx : ‖x‖ = 1) (hn : ¬ Ray d x) :
    ∃ (p : ℝ) (v : Ket Bool), 0 < p ∧ p ≤ 1 ∧ ‖v‖ = 1 ∧ ¬ Ray 1 (liftOne v) ∧
      0 < p^8 * qubitSuccess v ∧ p^8 * qubitSuccess v ≤ 1 ∧
      ∀ n, Nonempty (Runs (blocks d) (blocks 3) x ccz 8 n (p^8 * qubitSuccess v)) := by
  obtain ⟨T,z,c,v,he,hc,hc₁,hv,hns⟩ := local_path hd hx hn
  refine ⟨‖c‖^2,v,hc,hc₁,hv,hns,?_⟩
  rw [qubitSuccess, ← probability_eq hv]
  refine ⟨mul_pos (pow_pos hc _) ((positive_iff hv).mpr hns),
    (mul_le_of_le_one_left (probability_nonneg _) (pow_le_one₀ hc.le hc₁)).trans
      (probability_le _ hv), ?_⟩
  exact (reducedTrial T z).block_repetitions x ccz hx (reduced_mass T z he)
    (reduced_output T z he)

end RankTransfer.Concentration
