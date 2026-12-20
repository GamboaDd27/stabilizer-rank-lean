module

public import RankTransfer.SteaneCircuit
public import RankTransfer.VariableWidth

/-!
Paper statements with the structural laws and preparation circuit supplied.
The original parameterized theorems are still available for reuse.
-/
@[expose] public section
noncomputable section
namespace RankTransfer
open Pauli Qubits

namespace Qubits

/-- Lemma 7. Any positive error tolerance admits a finite preparation. -/
theorem finite_preparation {d : ℕ} (hd : 0 < d) (x : Q d) (hx : ‖x‖ = 1)
    (hns : ¬ Ray d x) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ∃ (Y : ℕ) (M : Fin Y → Bool → Words B (Bits d) → ℂ),
      IsTP M ∧ (∀ k, ParallelFree (fun _ : Fin k => M) (grouped (blocks d) k B) (tRays k)) ∧
      prob M (copies B x) true < ε :=
  finite_instrument hd pauli_laws (steane_implementation d) x hx hns hε

/-- Theorem 1. Hardness of T at error 1/2 is one side of the equivalence. -/
theorem hardness_equivalence : THard ↔ AllHard :=
  hardness_iff_concrete steane_implementation

theorem all_pure_of_fidelity (seed : TFidelity) : AllHard :=
  all_pure_concrete seed steane_implementation

theorem near_one_of_fidelity (seed : TFidelity) :
    ∀ (d : ℕ), 0 < d → ∀ x : Q d, ‖x‖ = 1 → ¬ Ray d x →
      ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ δ : ℝ, 0 ≤ δ →
        δ ≤ 1 - Real.exp (-α * m) →
        (2 : ℝ) ^ (c * m) ≤ (chi (blocks d m) δ (copies m x) : ℝ) :=
  all_pure_near_one seed pauli_laws slice_blocks steane_implementation

end Qubits

namespace Products
variable {d D : ℕ} {δ : ℝ}

theorem positive_to_uniform_of_hard (hd : 0 < d) (hard : THard)
    (u : Rows d) (hu : ∀ m i, ‖u m i‖ = 1) : PositiveGap u → UniformGrowth u :=
  positive_to_uniform_concrete hd (steane_implementation d) hard u hu

/-- Theorem 2 for a common width. -/
theorem product_criterion_of_hard (hd : 0 < d) (hard : THard)
    (u : Rows d) (hu : ∀ m i, ‖u m i‖ = 1) (hδ : 0 < δ) (hl : δ < 1) :
    Exponential u δ ↔ PositiveGap u :=
  product_criterion_concrete hd (steane_implementation d) hard u hu hδ hl

variable {w : Widths}

theorem variable_uniform_of_hard (hD : 0 < D) (h : ∀ m i, w m i ≤ D) (hard : THard)
    (u : VariableRows w) (hu : ∀ m i, ‖u m i‖ = 1) (hp : VariableGap u) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      (1 - δ^2) * (2 : ℝ) ^ (c*m) ≤ variableRank u m δ :=
  variable_uniform hD h (steane_implementation D) hard u hu hp

/-- Theorem 2 on the original register for bounded, possibly unequal widths. -/
theorem variable_criterion_of_hard (hD : 0 < D) (h : ∀ m i, w m i ≤ D) (hard : THard)
    (u : VariableRows w) (hu : ∀ m i, ‖u m i‖ = 1) (hδ : 0 < δ) (hl : δ < 1) :
    VariableExponential u δ ↔ VariableGap u :=
  variable_criterion hD h (steane_implementation D) hard u hu hδ hl

end Products
end RankTransfer
