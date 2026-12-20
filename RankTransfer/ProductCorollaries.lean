module

public import RankTransfer.MainResults
public import RankTransfer.QubitGap

/-!
Two consequences of the finite product estimates. The positive rate is
uniform over all rows with the same gap bound. The subexponential upper
bound needs no hardness hypothesis.
-/
@[expose] public section
noncomputable section
open scoped Topology
namespace RankTransfer.Products
open Pauli Qubits Qubits.Distill Filter

/-- A single exponent and length threshold work for every row with
mean infidelity at least a, including every error below one. -/
theorem uniform_rows {d : ℕ} (hd : 0 < d) (hard : THard) {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∃ n : ℕ, ∀ m ≥ n, ∀ u : Fin m → Q d,
      (∀ i, ‖u i‖ = 1) → a*m ≤ ∑ i, gap (u i) →
      ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
        (1 - δ^2) * (2 : ℝ) ^ (c*m) ≤ (chi (blocks d m) δ (tensor u) : ℝ) :=
  uniform_for_gap hd pauli_laws (restriction_blocks d) (steane_implementation d) hard ha

private theorem qubit_rank {m : ℕ} (u : Fin m → Ket Bool) {δ : ℝ} (hd : 0 ≤ δ) :
    chi (blocks 1 m) δ (tensor (liftOne ∘ u)) ≤ chi (Ray m) δ (tensor u) := by
  let L := permute (singles m).symm
  obtain ⟨v,hv,he⟩ := chi_attained (S := Ray) (fun _ => Ray.basis) hd (tensor u)
  apply Nat.sInf_le
  refine ⟨L v, hv.map L (fun s hs => blocks_one.mpr ?_), ?_⟩
  · convert hs using 1
    apply PiLp.ext; intro w; simp [L, permute]
  · change ‖L (tensor u) - L v‖ ≤ δ
    rw [← map_sub]
    exact (sq_le_sq₀ (norm_nonneg _) hd).mp ((permute_sq _ _).trans_le
      ((sq_le_sq₀ (norm_nonneg _) hd).mpr he))

/-- Corollary 8. Both constants precede the product, so the inputs can
be chosen arbitrarily at each length, even after the threshold is fixed. -/
theorem nonidentical_qubits (hard : THard) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n : ℕ, ∀ m ≥ n, ∀ u : Fin m → Ket Bool,
      (∀ i, ‖u i‖ = 1) → (∀ i, peak (u i) ≤ 1 - ε) →
      ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
        (1 - δ^2) * (2 : ℝ) ^ (c*m) ≤ (chi (Ray m) δ (tensor u) : ℝ) := by
  obtain ⟨c,hc,n,hr⟩ := uniform_rows (d := 1) (by decide) hard (half_pos hε)
  refine ⟨c,hc,n,fun m hm u hu hp δ hd hl => ?_⟩
  have hn (i) : ‖liftOne (u i)‖ = 1 := by
    have e : ‖liftOne (u i)‖ ^ 2 = ‖u i‖ ^ 2 := permute_sq (Equiv.funUnique (Fin 1) Bool) _
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (e.trans (by rw [hu]))
  refine (hr m hm (liftOne ∘ u) hn ?_ δ hd hl).trans (Nat.cast_le.mpr (qubit_rank u hd))
  calc
    _ = ∑ _ : Fin m, ε / 2 := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [Function.comp_apply, qubit_gap (hn i)]
      change ε/2 ≤ (1 - peak (u i))/2
      linarith [hp i]

/-- Every positive exponential rate eventually exceeds the rank. This
also controls sparse subsequences on which the rank might be large. -/
def Subexponential (r : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ m : ℕ in atTop, r m < (2 : ℝ) ^ (c*m)

theorem subexponential_of_mean_gap {d : ℕ} (u : Rows d) (hu : ∀ m i, ‖u m i‖ = 1)
    (h : Tendsto (fun m => (∑ i, gap (u m i)) / (m : ℝ)) atTop (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) : Subexponential (fun m => rankAt u m δ) := by
  intro c hc
  obtain ⟨a,ha,n,hn⟩ := gap_at_scale (basis_laws d) hd hc
  filter_upwards [(tendsto_order.mp h).2 a ha, eventually_ge_atTop n,
    eventually_gt_atTop 0] with m hsmall hm hm'
  have hp : (0 : ℝ) < m := by exact_mod_cast hm'
  exact lt_of_not_ge fun he => ((div_lt_iff₀ hp).mp hsmall).not_ge (hn m hm (u m) (hu m) he)

/-- The same upper bound on the unpadded register for bounded widths. -/
theorem variable_subexponential {D : ℕ} {d : Widths} (hD : ∀ m i, d m i ≤ D)
    (u : VariableRows d) (hu : ∀ m i, ‖u m i‖ = 1)
    (h : Tendsto (fun m => (∑ i, gap (u m i)) / (m : ℝ)) atTop (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) : Subexponential (fun m => variableRank u m δ) := by
  simp_rw [← padded_rank_at hD]
  apply subexponential_of_mean_gap _ (fun m i => (pad_norm _ _).trans (hu m i)) _ hd
  simpa only [padded, gap_pad _ _ (hu _ _)] using h

end RankTransfer.Products
