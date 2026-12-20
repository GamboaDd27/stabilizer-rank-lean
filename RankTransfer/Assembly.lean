module

public import RankTransfer.Qubits
public import RankTransfer.Steane
public import RankTransfer.Face

/-!
Interface between the finite circuit and the asymptotic estimates.
SteaneCircuit proves the implementation. MainResults supplies it and
the structural laws to the parameterized theorems.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits
open Pauli Steane

/-- Operational interface for a *specified finite* Steane tree with leaf
    projection, H twirl, and r independent attempts. The parameters a,b are
    sorted Bloch magnitudes, z is signed, and p is the leaf probability.
    No threshold, convergence, or asymptotic rank statement occurs here. -/
def SteaneImplementation (d : ℕ) : Prop :=
  ∀ x : Q d, ‖x‖ = 1 → ∀ w : Q 1, XZPath x w → w ≠ 0 → ¬ Ray 1 w →
    ∃ a b z p : ℝ, 0 ≤ b ∧ b ≤ a ∧ z^2 ≤ b^2 ∧
      a^2 + b^2 + z^2 = 1 ∧ a < 1 ∧ 0 < p ∧ p ≤ 1 ∧
      ∀ n r : ℕ, 0 < r →
        let B := r * 7^n
        let u := ((a+b)/2)^2
        ∃ (Y : ℕ) (M : Fin Y → Bool → Words B (Bits d) → ℂ),
          IsTP M ∧
          (∀ k, ParallelFree (fun _ : Fin k => M) (grouped (blocks d) k B) (tRays k)) ∧
          prob M (copies B x) true ≤
            err (iterate u n) + (1 - p^(7^n : ℕ) * success u n)^r

/-- A strict margin is needed for the neighborhood argument for unequal inputs. -/
theorem finite_instrument {d : ℕ} (hd : 0 < d) (laws : Laws Ray)
    (realize : SteaneImplementation d) (x : Q d) (hx : ‖x‖ = 1) (hns : ¬ Ray d x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ∃ (Y : ℕ) (M : Fin Y → Bool → Words B (Bits d) → ℂ),
      IsTP M ∧ (∀ k, ParallelFree (fun _ : Fin k => M) (grouped (blocks d) k B) (tRays k)) ∧
      prob M (copies B x) true < ε := by
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨w, path, hw, hwR⟩ := Pauli.reduce laws d x hns
    obtain ⟨a, b, z, p, hb, hba, hz, hu, ha, hp, hp1, factory⟩ :=
      realize x hx w path hw hwR
    have he : 0 < 1 - a := by linarith
    obtain ⟨hl, hmid, hh⟩ := uniform_gap he (show a ≤ 1 - (1 - a) by linarith) hb hba hz hu
    obtain ⟨n, r, hr, herror⟩ := finite_with_leaves (hl.trans_le hmid) hh hp hp1 hε
    obtain ⟨Y, M, tp, free, bound⟩ := factory n r hr
    exact ⟨r*7^n, by positivity, Y, M, tp, free, bound.trans_lt herror⟩

theorem build_preparation {d : ℕ} (hd : 0 < d) (laws : Laws Ray)
    (realize : SteaneImplementation d) (x : Q d) (hx : ‖x‖ = 1) (hns : ¬ Ray d x) :
    ∃ B, Nonempty (Preparation (blocks d) tRays x B) := by
  obtain ⟨B, hB, Y, M, tp, free, he⟩ := finite_instrument hd laws realize x hx hns
    (show (0 : ℝ) < 1/100000000 by norm_num)
  exact ⟨B, ⟨⟨hB, Y, M, tp, he.le, free⟩⟩⟩

/-- Uniform in the error. The exponent can depend on the fixed input state. -/
theorem all_pure (seed : TFidelity) (laws : Laws Ray)
    (drop : ∀ d, SliceClosed (blocks d)) (realize : ∀ d, SteaneImplementation d) :
    ∀ (d : ℕ), 0 < d → ∀ x : Q d, ‖x‖ = 1 → ¬ Ray d x →
      ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
        (1 - δ^2) * (2 : ℝ) ^ (c * m) ≤ (chi (blocks d m) δ (copies m x) : ℝ) := by
  intro d hd x hx hns
  exact universal (drop d) (blocks_basis d) t_closed (seed_of_fidelity seed) hx
    (build_preparation hd laws (realize d) x hx hns)

/-- Near-one error window, with no error-dependent prefactor. -/
theorem all_pure_near_one (seed : TFidelity) (laws : Laws Ray)
    (drop : ∀ d, SliceClosed (blocks d)) (realize : ∀ d, SteaneImplementation d) :
    ∀ (d : ℕ), 0 < d → ∀ x : Q d, ‖x‖ = 1 → ¬ Ray d x →
      ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ δ : ℝ, 0 ≤ δ →
        δ ≤ 1 - Real.exp (-α * m) →
        (2 : ℝ) ^ (c * m) ≤ (chi (blocks d m) δ (copies m x) : ℝ) := by
  intro d hd x hx hns
  exact near_one (drop d) (blocks_basis d) t_closed (seed_of_fidelity seed) hx
    (build_preparation hd laws (realize d) x hx hns)

/-- Circuit-specialized statement. The operational data for the eight-copy
    circuit are supplied by Runs, separately from the exact scalar calculation. -/
theorem face_bound {x : Q 1} (hx : ‖x‖ = 1) (seed : TFidelity)
    (drop : SliceClosed (blocks 1)) (run : ∀ n, Nonempty (Face.Runs (blocks 1) tRays x n))
    (m : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hlt : δ < 1) :
    (1 - δ ^ 2) * (1000048/1000000 : ℝ) ^ (m / 8) ≤
       (chi (blocks 1 m) δ (copies m x) : ℝ) := by
  obtain ⟨D⟩ := run (m/8)
  exact Face.explicit (seed_of_fidelity seed) t_closed drop (blocks_basis 1) hx D hd hlt

end RankTransfer.Qubits

