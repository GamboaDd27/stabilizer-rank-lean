module

public import RankTransfer.CCZ.Trial
public import RankTransfer.Distill.Repetition
public import RankTransfer.Concrete

/-!
Section 7.1. Repeating the eight-copy face trial proves the protocol
hypothesis. The two rank bounds use only the external CCZ overlap estimate.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Concentration
open Qubits Qubits.Concentrate

theorem face_trials : FaceTrials := by
  intro n
  rw [face_probability]
  apply trial.repetitions faceKet ccz Parity.input_unit success_probability _ n
  intro y hy
  obtain ⟨c,he,_⟩ := accepted y hy
  exact ⟨c,he⟩

theorem face_ccz_of_fidelity (seed : CCZFidelity) (m : ℕ) {δ : ℝ}
    (hd : 0 ≤ δ) (hl : δ < 1) :
    (1 - δ^2) * faceBase ^ (m / 8) ≤
      (chi (blocks 1 m) δ (copies m faceKet) : ℝ) :=
  face_ccz_bound seed (slice_blocks 1) face_trials m hd hl

theorem face_ccz_floor_of_fidelity (seed : CCZFidelity) (m : ℕ) {δ : ℝ}
    (hd : 0 ≤ δ) (hl : δ < 1) :
    (1 - δ^2) * (100279 / 100000 : ℝ) ^ (m / 8) ≤
      (chi (blocks 1 m) δ (copies m faceKet) : ℝ) :=
  face_ccz_floor_concrete seed face_trials m hd hl

end RankTransfer.Concentration
