import RankTransfer

/-!
A reader's version of the five principal statements. Lean checks that each
exported proof has the displayed type by definitional equality. The predicates
for the hypotheses are shared with the library. See ASSUMPTIONS.md.
-/

open RankTransfer RankTransfer.Pauli RankTransfer.Qubits RankTransfer.Products
open scoped InnerProductSpace
noncomputable section

-- Theorem 1. In particular, a T lower bound is on the left of the equivalence.
example (laws : Laws Ray) (drop : ∀ d, SliceClosed (blocks d))
    (realize : ∀ d, SteaneImplementation d) :
    (∃ g : ℝ, 0 < g ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (2 : ℝ) ^ (g * k) ≤ (chi (Ray k) (1/2) (copies k magic) : ℝ)) ↔
    (∀ d : ℕ, 0 < d → ∀ x : Q d, ‖x‖ = 1 → ¬ Ray d x →
      ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
        (1 - δ^2) * (2 : ℝ) ^ (c * m) ≤ (chi (blocks d m) δ (copies m x) : ℝ)) :=
  hardness_iff laws drop realize

-- Theorem 2. Each row contains m normalized vectors of the same width d.
example {d : ℕ} {δ : ℝ} (hd : 0 < d) (laws : Laws Ray)
    (drop : RestrictionClosed (blocks d)) (realize : SteaneImplementation d)
    (frames : BasisLaws d) (hard : THard) (u : ∀ m : ℕ, Fin m → Q d)
    (hu : ∀ m i, ‖u m i‖ = 1) (hδ : 0 < δ) (hl : δ < 1) :
    (∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      (2 : ℝ) ^ (c * m) ≤ (chi (blocks d m) δ (tensor (u m)) : ℝ)) ↔
    (∃ a : ℝ, 0 < a ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      a * (m : ℝ) ≤ ∑ i, (1 - ⨆ s : UnitRay d, ‖⟪s.val, u m i⟫_ℂ‖ ^ 2)) :=
  product_criterion hd laws drop realize frames hard u hu hδ hl

-- Theorem 2, necessity alone. There is no T-state or preparation argument here.
example {d : ℕ} {δ : ℝ} (frames : BasisLaws d) (u : Rows d)
    (hu : ∀ m i, ‖u m i‖ = 1) (hδ : 0 < δ) :
    Exponential u δ → PositiveGap u :=
  exponential_to_gap frames u hu hδ

-- Section 7.1, equation (16). Natural number division counts complete groups.
example (seed : Concentration.CCZFidelity) (drop : SliceClosed (blocks 1))
    (protocol : Concentration.FaceTrials) (m : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hl : δ < 1) :
    (1 - δ^2) * (100279 / 100000 : ℝ) ^ (m / 8) ≤
      (chi (blocks 1 m) δ (copies m Concentration.faceKet) : ℝ) :=
  Concentration.face_ccz_floor seed drop protocol m hd hl

-- Proposition 10. The parity protocol is a separate hypothesis.
example {x : Q 1} (hx : ‖x‖ = 1) (seed : TFidelity) (drop : SliceClosed (blocks 1))
    (run : ∀ n, Nonempty (Face.Runs (blocks 1) tRays x n))
    (m : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hl : δ < 1) :
    (1 - δ^2) * (1000048 / 1000000 : ℝ) ^ (m / 8) ≤
      (chi (blocks 1 m) δ (copies m x) : ℝ) :=
  face_bound hx seed drop run m hd hl

-- Boundary check. Every unit stabilizer has gap zero in these coordinates.
example {d : ℕ} (x : Q d) (hr : Ray d x) (hx : ‖x‖ = 1) : gap x = 0 := by
  have h := gap_le hx (⟨x, hr, hx⟩ : UnitRay d)
  change gap x ≤ 1 - ‖⟪x, x⟫_ℂ‖ ^ 2 at h
  rw [inner_self_eq_norm_sq_to_K, hx] at h
  exact le_antisymm (by simpa using h) (gap_bounds hx).1

-- A concrete non-stabilizer input under the same laws as Theorem 1.
example (laws : Laws Ray) : ∃ x : Q 1, ‖x‖ = 1 ∧ ¬ Ray 1 x :=
  ⟨copies 1 magic, t_unit, t_nonstabilizer laws⟩
