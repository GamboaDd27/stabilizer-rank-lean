module

public import RankTransfer.Padding
public import RankTransfer.Concrete

/-!
Theorem 2 for heterogeneous products. A row lives on the sum of its
actual widths. The enumeration of wires in that register is fixed by
an equivalence. Padding is only used to invoke the fixed-width results.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Products
open Pauli Qubits
variable {m D : ℕ} {δ : ℝ}

def enumerate (d : Fin m → ℕ) : (Σ i, Fin (d i)) ≃ Fin (∑ i, d i) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])

def variableTensor (d : Fin m → ℕ) (u : ∀ i, Q (d i)) : Q (∑ i, d i) :=
  WithLp.toLp 2 fun w => ∏ i, u i (fun j => w (enumerate d ⟨i,j⟩))

def placement {n : ℕ} (h : n ≤ D) : Fin n ⊕ Fin (D-n) ≃ Fin D :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))

theorem padded_rank {d : Fin m → ℕ} (h : ∀ i, d i ≤ D) (u : ∀ i, Q (d i)) (δ : ℝ) :
    chi (blocks D m) δ (tensor fun i => pad (placement (h i)) (u i)) =
      chi (Ray (∑ i, d i)) δ (variableTensor d u) := by
  let r := fun i => D - d i
  let e := fun i => placement (h i)
  let p : Fin (∑ i, d i) ⊕ Fin (∑ i, r i) ≃ Fin (m*D) :=
    (Equiv.sumCongr (enumerate d).symm (enumerate r).symm).trans
      ((Equiv.sigmaSumDistrib (fun i => Fin (d i)) (fun i => Fin (r i))).symm.trans
        ((Equiv.sigmaEquivProdOfEquiv e).trans finProdFinEquiv))
  have hl (i) (j : Fin (d i)) :
      p (.inl (enumerate d ⟨i,j⟩)) = finProdFinEquiv (i, e i (.inl j)) := by
    unfold p
    rw [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply]
    rfl
  have hr (i) (j : Fin (r i)) :
      p (.inr (enumerate r ⟨i,j⟩)) = finProdFinEquiv (i, e i (.inr j)) := by
    unfold p
    rw [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_apply_apply]
    rfl
  have eq : tensor (fun i => pad (e i) (u i)) =
      permute (regroup m D Bool) (pad p (variableTensor d u)) := by
    apply PiLp.ext
    intro w
    let z := regroup m D Bool w
    have hw (i : Fin m) (j : Fin D) : z (finProdFinEquiv (i,j)) = w i j := by simp [z,regroup]
    have hz : (∀ i, (fun j => w i (e i (.inr j))) = zeroWord (r i)) ↔
        (fun j => z (p (.inr j))) = zeroWord (∑ i, r i) := by
      constructor
      · intro h₀
        funext j
        obtain ⟨⟨i,t⟩,rfl⟩ := (enumerate r).surjective j
        rw [hr, hw]
        exact congrFun (h₀ i) t
      · intro h₀ i
        funext j
        have he := congrFun h₀ (enumerate r ⟨i,j⟩)
        rw [hr, hw] at he
        exact he
    change (∏ i, pad (e i) (u i) (w i)) = pad p (variableTensor d u) z
    simp only [pad_coord, Finset.prod_ite_zero, Finset.mem_univ, true_implies]
    rw [if_congr hz rfl rfl]
    simp only [variableTensor, WithLp.ofLp_toLp, hl, hw]
  rw [eq, chi_grouped, chi_pad]

abbrev Widths := ∀ m : ℕ, Fin m → ℕ
abbrev VariableRows (d : Widths) := ∀ m : ℕ, (i : Fin m) → Q (d m i)

def variableRank {d : Widths} (u : VariableRows d) (m : ℕ) (δ : ℝ) : ℝ :=
  chi (Ray (∑ i, d m i)) δ (variableTensor (d m) (u m))

def VariableExponential {d : Widths} (u : VariableRows d) (δ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, (2 : ℝ) ^ (c*m) ≤ variableRank u m δ

def VariableGap {d : Widths} (u : VariableRows d) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, a * (m : ℝ) ≤ ∑ i, gap (u m i)

variable {d : Widths}

def padded (h : ∀ m i, d m i ≤ D) (u : VariableRows d) : Rows D :=
  fun m i => pad (placement (h m i)) (u m i)

theorem padded_rank_at (h : ∀ m i, d m i ≤ D) (u : VariableRows d) (m : ℕ) (δ : ℝ) :
    rankAt (padded h u) m δ = variableRank u m δ :=
  congrArg Nat.cast (padded_rank (h m) (u m) δ)

theorem padded_exponential (h : ∀ m i, d m i ≤ D) (u : VariableRows d) :
    Exponential (padded h u) δ ↔ VariableExponential u δ := by
  simp only [Exponential, padded_rank_at, VariableExponential]

theorem padded_gap (h : ∀ m i, d m i ≤ D) (u : VariableRows d) (hu : ∀ m i, ‖u m i‖ = 1) :
    PositiveGap (padded h u) ↔ VariableGap u := by
  simp only [PositiveGap, padded, gap_pad _ _ (hu _ _), VariableGap]

theorem variable_necessity (h : ∀ m i, d m i ≤ D) (u : VariableRows d)
    (hu : ∀ m i, ‖u m i‖ = 1) (hδ : 0 < δ) :
    VariableExponential u δ → VariableGap u :=
  fun hex => (padded_gap h u hu).mp (exponential_to_gap_concrete (padded h u)
    (fun m i => (pad_norm _ _).trans (hu m i)) hδ ((padded_exponential h u).mpr hex))

theorem variable_uniform (hD : 0 < D) (h : ∀ m i, d m i ≤ D)
    (realize : SteaneImplementation D) (hard : THard) (u : VariableRows d)
    (hu : ∀ m i, ‖u m i‖ = 1) (hp : VariableGap u) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      (1 - δ^2) * (2 : ℝ) ^ (c*m) ≤ variableRank u m δ := by
  have ht := positive_to_uniform_concrete hD realize hard (padded h u)
    (fun m i => (pad_norm _ _).trans (hu m i)) ((padded_gap h u hu).mpr hp)
  simpa only [UniformGrowth, padded_rank_at] using ht

theorem variable_criterion (hD : 0 < D) (h : ∀ m i, d m i ≤ D)
    (realize : SteaneImplementation D) (hard : THard) (u : VariableRows d)
    (hu : ∀ m i, ‖u m i‖ = 1) (hδ : 0 < δ) (hl : δ < 1) :
    VariableExponential u δ ↔ VariableGap u := by
  rw [← padded_exponential h, ← padded_gap h u hu]
  exact product_criterion_concrete hD realize hard _ (fun m i =>
    (pad_norm _ _).trans (hu m i)) hδ hl

end RankTransfer.Products
