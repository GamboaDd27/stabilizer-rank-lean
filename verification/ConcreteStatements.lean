import RankTransfer

/- Additional checks independent of the original statement lock. -/
open RankTransfer RankTransfer.Pauli RankTransfer.Qubits RankTransfer.Products
open RankTransfer.Concentration
open scoped InnerProductSpace
noncomputable section

example : Laws Ray := pauli_laws
example (d : ℕ) : SliceClosed (blocks d) := slice_blocks d
example (d : ℕ) : RestrictionClosed (blocks d) := restriction_blocks d
example (d : ℕ) : BasisLaws d := basis_laws d
example : ¬ Ray 1 (copies 1 magic) := t_nonstabilizer pauli_laws
example : AllHard → THard := half_of_all_concrete
example (realize : ∀ d, SteaneImplementation d) : THard ↔ AllHard :=
  hardness_iff_concrete realize

-- The transcript specification holds for every length, including n = 0.
example (n : ℕ) : Nonempty (Face.Runs (blocks 1) tRays faceKet n) := face_runs n
example : ‖Parity.accepted Parity.input‖ ^ 2 = 35/648 := by
  rw [Parity.success, Face.output_eq]

-- Proposition 10, specialized to the actual normalized face-center input.
example (seed : TFidelity) (m : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hl : δ < 1) :
    (1 - δ^2) * (1000048 / 1000000 : ℝ) ^ (m / 8) ≤
      (chi (blocks 1 m) δ (copies m faceKet) : ℝ) :=
  face_bound_concrete seed m hd hl

-- The separate CCZ protocol still needs FaceTrials.
example (seed : CCZFidelity) (protocol : FaceTrials) (m : ℕ) {δ : ℝ}
    (hd : 0 ≤ δ) (hl : δ < 1) :
    (1 - δ^2) * (100279 / 100000 : ℝ) ^ (m / 8) ≤
      (chi (blocks 1 m) δ (copies m faceKet) : ℝ) :=
  face_ccz_floor_concrete seed protocol m hd hl

example {d : ℕ} {δ : ℝ} (hd : 0 < d) (realize : SteaneImplementation d)
    (hard : THard) (u : Rows d) (hu : ∀ m i, ‖u m i‖ = 1) (hδ : 0 < δ) (hl : δ < 1) :
    Exponential u δ ↔ PositiveGap u :=
  product_criterion_concrete hd realize hard u hu hδ hl

-- The variable-width rank is computed on the original, unpadded register.
variable {D : ℕ} {d : ∀ m : ℕ, Fin m → ℕ} (h : ∀ m i, d m i ≤ D)
    (u : ∀ m : ℕ, (i : Fin m) → Q (d m i)) (hu : ∀ m i, ‖u m i‖ = 1)
include h hu

example {δ : ℝ} (hd : 0 < δ) : VariableExponential u δ → VariableGap u :=
  variable_necessity h u hu hd

example (hD : 0 < D) (realize : SteaneImplementation D) (hard : THard)
    {δ : ℝ} (hd : 0 < δ) (hl : δ < 1) :
    (∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      (2 : ℝ) ^ (c * m) ≤
        (chi (Ray (∑ i, d m i)) δ (variableTensor (d m) (u m)) : ℝ)) ↔
    (∃ a : ℝ, 0 < a ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      a * (m : ℝ) ≤ ∑ i, (1 - ⨆ s : UnitRay (d m i), ‖⟪s.val, u m i⟫_ℂ‖ ^ 2)) :=
  variable_criterion hD h realize hard u hu hd hl
