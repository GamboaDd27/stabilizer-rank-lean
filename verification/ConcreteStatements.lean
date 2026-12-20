import RankTransfer

/- Concrete claims covered by the separate v1 digest. -/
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

-- Proposition 5. The distribution factors on x, with no condition on the approximant.
section Finite
variable {n k : ℕ} {g δ : ℝ} {p : Fin k → ℝ} {Y : Type} [Fintype Y] {x : Q n}
    (D : Instrument (Ray n) (tRays k) Y) (hx : ‖x‖ = 1)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (law : ∀ a, (∑ y, ‖D.op y x a‖ ^ 2) = ∏ i, if a i then p i else 1 - p i)
    (hd : 0 ≤ δ)
include hx hp law hd

example (hk : (2 : ℝ) ^ (g*k) ≤ (chi (Ray k) (1/2) (copies k magic) : ℝ)) :
    (1 - δ^2) / 5 * (∏ i, (2 : ℝ)^g / (1 + 2 * Real.sqrt (p i * (1 - p i)))) ≤
      (chi (Ray n) δ x : ℝ) :=
  finite_transfer D hk hx hp law hd

example (hg : 0 < g)
    (hk : (2 : ℝ) ^ (g*k) ≤ (chi (Ray k) (1/2) (copies k magic) : ℝ))
    (he : ∀ i, p i ≤ ((2 : ℝ) ^ (g / 4) - 1)^2) :
    (1 - δ^2) / 5 * (2 : ℝ) ^ (g / 2 * k) ≤ (chi (Ray n) δ x : ℝ) :=
  finite_transfer_uniform D hg hk hx hp law he hd

-- Stronger hypothesis across lengths removes the factor five.
example (hg : 0 < g) {k₀ : ℕ}
    (h : ∀ l ≥ k₀, (2 : ℝ) ^ (g*l) ≤ (chi (Ray l) (1/2) (copies l magic) : ℝ))
    (hk : 0 < k) :
    (1 - δ^2) * (∏ i, (2 : ℝ)^g / (1 + 2 * Real.sqrt (p i * (1 - p i)))) ≤
      (chi (Ray n) δ x : ℝ) :=
  finite_transfer_of_exponent D hg h hk hx hp law hd

end Finite

-- Decay at any exponential rate is equivalent to fixed-error hardness.
example : THard ↔ ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    ∀ j : ℕ, 0 < j → ∀ r : ℕ, ∀ v, RankLE (Ray j) r v →
      ‖⟪copies j magic, v⟫_ℂ‖ ^ 2 ≤ (r : ℝ) * q^j * ‖v‖ ^ 2 :=
  hardness_iff_t_overlap

example : THard ↔ ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    ∀ j : ℕ, 0 < j → ∀ r : ℕ, ∀ v, RankLE (blocks 3 j) r v →
      ‖⟪copies j ccz, v⟫_ℂ‖ ^ 2 ≤ (r : ℝ) * q^j * ‖v‖ ^ 2 :=
  hardness_iff_ccz_overlap

example {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hf : Fidelity Ray magic q) :
    Fidelity (blocks 3) ccz (q^2) := Catalysis.ccz_of_t hq hq₁ hf

example {g : ℝ} (hg : 0 < g) {k₀ : ℕ}
    (h : ∀ l ≥ k₀, (2 : ℝ) ^ (g*l) ≤ (chi (Ray l) (1/2) (copies l magic) : ℝ)) :
    ∀ (d : ℕ), 0 < d → ∀ x : Q d, ‖x‖ = 1 → ¬ Ray d x →
      ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ m : ℕ, ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
        (1 - δ^2) * (1 - p * (1 - (2 : ℝ)^(-2*g)))⁻¹ ^ (m / 8) ≤
          (chi (blocks d m) δ (copies m x) : ℝ) := catalytic_rate_of_exponent hg h

example : TFidelity → THard := hard_of_t_fidelity
example : CCZFidelity → THard := hard_of_ccz_fidelity

example (seed : TFidelity) (m : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hl : δ < 1) :
    (1 - δ^2) * (1001396 / 1000000 : ℝ) ^ (m / 8) ≤
      (chi (blocks 1 m) δ (copies m faceKet) : ℝ) :=
  face_catalytic_bound seed m hd hl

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

section ExactOutputs
omit h hu
open RankTransfer.Qubits.Distill

-- The probability is the sum of actual accepted branch masses.
example (v : Ket Bool) (hv : ‖v‖ = 1) :
    (∑ y, if Concentrate.trial.ok y then
      ‖act (Concentrate.trial.M y) (copies 8 v)‖^2 else 0) =
      (1 - (Parity.bloch v).x^6 - (Parity.bloch v).y^6 - (Parity.bloch v).z^6) / 3 :=
  Concentrate.probability_eq hv

example (x : Q 1) (hx : ‖x‖ = 1) (n : ℕ) :
    Nonempty (Runs (blocks 1) (blocks 3) x ccz 8 n
      ((1 - (Parity.bloch (single x)).x^6 - (Parity.bloch (single x)).y^6 -
        (Parity.bloch (single x)).z^6) / 3)) :=
  qubit_trials hx n

example (x : Q 1) (hx : ‖x‖ = 1) :
    0 < qubitSuccess (single x) ↔ ¬ Ray 1 x := qubit_success_iff hx

example : qubitSuccess (single faceKet) = 8/27 := by
  change qubitSuccess Parity.input = _
  rw [qubitSuccess, Parity.input_eq]
  exact face_probability

example (j : ℕ) :
    ∃ T : Trial (Bool × Words j (Bits 3)) (Bits (2*j+1)),
      ∀ y, ∃ c : ℂ, act (T.M y) (Catalysis.joint (copies j ccz)) =
        c • copies (2*j+1) magic := Catalysis.chain j

example {j r : ℕ} (v : Ket (Words j (Bits 3))) (hv : RankLE (blocks 3 j) r v) :
    ‖⟪copies j ccz,v⟫_ℂ‖^2 *
      (chi (Ray (2*j+1)) (1/2) (copies (2*j+1) magic) : ℝ) ≤
      10 * (r : ℝ) * ‖v‖^2 := Catalysis.ccz_from_half hv

example (hard : THard) :
    ∃ g C : ℝ, 0 < g ∧ 1 ≤ C ∧
      ∀ (k : ℕ), 0 < k → ∀ x : Q k, ‖x‖ = 1 → ¬ Ray k x →
      ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ m : ℕ, ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
        (1 - δ^2) * (1 - p * (1 - (2 : ℝ)^(-2*g)))⁻¹ ^ (m / 8) ≤
          C * (chi (blocks k m) δ (copies m x) : ℝ) := catalytic_rate hard

example : THard ↔ AllHard := hardness_equivalence_catalytic

end ExactOutputs
