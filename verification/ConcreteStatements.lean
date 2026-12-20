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

-- The complete circuit and the two directions of Theorem 1.
example : ∀ d, SteaneImplementation d := steane_implementation

example {d : ℕ} (hd : 0 < d) (x : Q d) (hx : ‖x‖ = 1) (hns : ¬ Ray d x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ∃ (Y : ℕ) (M : Fin Y → Bool → Words B (Bits d) → ℂ),
      IsTP M ∧ (∀ k, ParallelFree (fun _ : Fin k => M) (grouped (blocks d) k B) (tRays k)) ∧
      prob M (copies B x) true < ε :=
  Qubits.finite_preparation hd x hx hns hε

example :
    (∃ g : ℝ, 0 < g ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (2 : ℝ) ^ (g * k) ≤ (chi (Ray k) (1/2) (copies k magic) : ℝ)) ↔
    (∀ d : ℕ, 0 < d → ∀ x : Q d, ‖x‖ = 1 → ¬ Ray d x →
      ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
        (1 - δ^2) * (2 : ℝ) ^ (c * m) ≤ (chi (blocks d m) δ (copies m x) : ℝ)) :=
  hardness_equivalence

example : TFidelity → AllHard := all_pure_of_fidelity

-- The transcript specification holds for every length, including n = 0.
example (n : ℕ) : Nonempty (Face.Runs (blocks 1) tRays faceKet n) := face_runs n
example : ‖Parity.accepted Parity.input‖ ^ 2 = 35/648 := by
  rw [Parity.success, Face.output_eq]

-- Proposition 10, specialized to the actual normalized face-center input.
example (seed : TFidelity) (m : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hl : δ < 1) :
    (1 - δ^2) * (1000048 / 1000000 : ℝ) ^ (m / 8) ≤
      (chi (blocks 1 m) δ (copies m faceKet) : ℝ) :=
  face_bound_concrete seed m hd hl

-- The original parameterized specialization remains available.
example (seed : CCZFidelity) (protocol : FaceTrials) (m : ℕ) {δ : ℝ}
    (hd : 0 ≤ δ) (hl : δ < 1) :
    (1 - δ^2) * (100279 / 100000 : ℝ) ^ (m / 8) ≤
      (chi (blocks 1 m) δ (copies m faceKet) : ℝ) :=
  face_ccz_floor_concrete seed protocol m hd hl

-- The exact trial probability and output are proved for every repetition count.
example : FaceTrials := face_trials
example (n : ℕ) : Nonempty (Runs (blocks 1) (blocks 3) faceKet ccz 8 n (8/27)) := by
  simpa only [face_probability] using face_trials n

example (seed : CCZFidelity) (m : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hl : δ < 1) :
    (1 - δ^2) * (100279 / 100000 : ℝ) ^ (m / 8) ≤
      (chi (blocks 1 m) δ (copies m faceKet) : ℝ) :=
  face_ccz_floor_of_fidelity seed m hd hl

-- Corollary 8 fixes the constants before quantifying over rows and errors.
example (hard : THard) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n : ℕ, ∀ m ≥ n, ∀ u : Fin m → Ket Bool,
      (∀ i, ‖u i‖ = 1) →
      (∀ i, max |(Parity.bloch (u i)).x|
        (max |(Parity.bloch (u i)).y| |(Parity.bloch (u i)).z|) ≤ 1 - ε) →
      ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
        (1 - δ^2) * (2 : ℝ) ^ (c*m) ≤ (chi (Ray m) δ (tensor u) : ℝ) :=
  nonidentical_qubits hard hε

open Filter
open scoped Topology

example {d : ℕ} (u : Rows d) (hu : ∀ m i, ‖u m i‖ = 1)
    (h : Tendsto (fun m => (∑ i, gap (u m i)) / (m : ℝ)) atTop (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) : ∀ c : ℝ, 0 < c → ∀ᶠ m : ℕ in atTop,
      (chi (blocks d m) δ (tensor (u m)) : ℝ) < (2 : ℝ) ^ (c*m) :=
  subexponential_of_mean_gap u hu h hd

example {d : ℕ} {δ : ℝ} (hd : 0 < d) (realize : SteaneImplementation d)
    (hard : THard) (u : Rows d) (hu : ∀ m i, ‖u m i‖ = 1) (hδ : 0 < δ) (hl : δ < 1) :
    Exponential u δ ↔ PositiveGap u :=
  product_criterion_concrete hd realize hard u hu hδ hl

example {d : ℕ} {δ : ℝ} (hd : 0 < d) (hard : THard) (u : Rows d)
    (hu : ∀ m i, ‖u m i‖ = 1) (hδ : 0 < δ) (hl : δ < 1) :
    (∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      (2 : ℝ) ^ (c * m) ≤ (chi (blocks d m) δ (tensor (u m)) : ℝ)) ↔
    (∃ a : ℝ, 0 < a ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      a * (m : ℝ) ≤ ∑ i, (1 - ⨆ s : UnitRay d, ‖⟪s.val, u m i⟫_ℂ‖ ^ 2)) :=
  product_criterion_of_hard hd hard u hu hδ hl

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

example (hD : 0 < D) (hard : THard) {δ : ℝ} (hd : 0 < δ) (hl : δ < 1) :
    (∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      (2 : ℝ) ^ (c * m) ≤
        (chi (Ray (∑ i, d m i)) δ (variableTensor (d m) (u m)) : ℝ)) ↔
    (∃ a : ℝ, 0 < a ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      a * (m : ℝ) ≤ ∑ i, (1 - ⨆ s : UnitRay (d m i), ‖⟪s.val, u m i⟫_ℂ‖ ^ 2)) :=
  variable_criterion_of_hard hD h hard u hu hd hl

-- The upper bound has no hardness hypothesis and uses the original register.
example (hz : Tendsto (fun m => (∑ i, gap (u m i)) / (m : ℝ)) atTop (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) : ∀ c : ℝ, 0 < c → ∀ᶠ m : ℕ in atTop,
      (chi (Ray (∑ i, d m i)) δ (variableTensor (d m) (u m)) : ℝ) < (2 : ℝ) ^ (c*m) :=
  variable_subexponential h u hu hz hd
