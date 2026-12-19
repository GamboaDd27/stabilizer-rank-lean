module

public import RankTransfer.NormalForm
public import RankTransfer.FaceCircuit
public import RankTransfer.ProductCriterion

/-!
Specializations with the structural laws and parity circuit proved.
The older parameterized theorems remain available with their original types.
-/
@[expose] public section
noncomputable section
namespace RankTransfer
open Pauli Qubits Concentration

namespace Qubits

/-- Proposition 10. The only external input is the T overlap estimate. -/
theorem face_bound_concrete (seed : TFidelity) (m : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hl : δ < 1) :
    (1 - δ ^ 2) * (1000048/1000000 : ℝ) ^ (m / 8) ≤
      (chi (blocks 1 m) δ (copies m faceKet) : ℝ) :=
  face_bound face_unit seed (slice_blocks 1) face_runs m hd hl

theorem half_of_all_concrete : AllHard → THard := half_of_all pauli_laws

theorem hardness_iff_concrete (realize : ∀ d, SteaneImplementation d) : THard ↔ AllHard :=
  hardness_iff pauli_laws slice_blocks realize

theorem all_pure_concrete (seed : TFidelity) (realize : ∀ d, SteaneImplementation d) :
    AllHard := all_pure seed pauli_laws slice_blocks realize

end Qubits

theorem Concentration.face_ccz_floor_concrete (seed : CCZFidelity) (protocol : FaceTrials)
    (m : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hl : δ < 1) :
    (1 - δ^2) * (100279 / 100000 : ℝ) ^ (m / 8) ≤
      (chi (blocks 1 m) δ (copies m faceKet) : ℝ) :=
  face_ccz_floor seed (slice_blocks 1) protocol m hd hl

namespace Products
variable {d : ℕ} {δ : ℝ}

/-- Necessity in Theorem 2, without a hardness or circuit hypothesis. -/
theorem exponential_to_gap_concrete (u : Rows d) (hu : ∀ m i, ‖u m i‖ = 1)
    (hδ : 0 < δ) : Exponential u δ → PositiveGap u :=
  exponential_to_gap (basis_laws d) u hu hδ

theorem positive_to_uniform_concrete (hd : 0 < d) (realize : SteaneImplementation d)
    (hard : THard) (u : Rows d) (hu : ∀ m i, ‖u m i‖ = 1) :
    PositiveGap u → UniformGrowth u :=
  positive_to_uniform hd pauli_laws (restriction_blocks d) realize hard u hu

theorem product_criterion_concrete (hd : 0 < d) (realize : SteaneImplementation d)
    (hard : THard) (u : Rows d) (hu : ∀ m i, ‖u m i‖ = 1) (hδ : 0 < δ) (hl : δ < 1) :
    Exponential u δ ↔ PositiveGap u :=
  product_criterion hd pauli_laws (restriction_blocks d) realize (basis_laws d) hard u hu hδ hl

end Products
end RankTransfer
