module

public import RankTransfer.Concentration
public import RankTransfer.Distill.PathSum
public import RankTransfer.Truncation

/-!
Tensor powers remove a constant loss from an exponential squared-overlap
estimate. We take powers of an arbitrary finite witness, with no product
assumption on its stabilizer decomposition inside one copy.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace RankTransfer
open Pauli Qubits Qubits.Distill

variable {A : Type} [Fintype A] {n j d r : ℕ}

/-- Expand the product of n copies of a span of r atoms into at most r^n atoms. -/
theorem RankLE.copies {S : Ket A → Prop} {T : Ket (Words n A) → Prop}
    {v : Ket A} (hv : RankLE S r v)
    (ht : ∀ u : Fin n → Ket A, (∀ i, S (u i)) → T (tensor u)) :
    RankLE T (r ^ n) (copies n v) := by
  obtain ⟨s,hs,hm⟩ := hv
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (Fin n → Fin r) = r ^ n by simp)).symm
  let atom (a : Fin n → Fin r) := tensor (s ∘ a)
  refine ⟨atom ∘ e, fun a => ht _ (fun i => hs (e a i)), ?_⟩
  rw [e.surjective.range_comp]
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
  refine ⟨fun a => ∏ i, c (a i), ?_⟩
  have he (b : A) : v b = ∑ i, c i * s i b := by
    rw [← hc, ← basis_coeff, inner_sum]
    simp only [inner_smul_right, basis_coeff]
  apply PiLp.ext
  intro w
  rw [← basis_coeff, inner_sum]
  simp only [inner_smul_right, basis_coeff, atom, RankTransfer.copies, tensor,
    Function.comp_apply, he, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => c a * s a (w i))).symm

namespace Qubits

/-- Closure under grouping independent copies of entire blocks of d-qubit registers. -/
theorem tensor_blocks (u : Fin n → Ket (Words j (Bits d))) (hu : ∀ i, blocks d j (u i)) :
    grouped (blocks d) n j (tensor u) := by
  let e := regroup n j (Bits d)
  let f := regroup (n*j) d Bool
  refine ⟨permute e.symm (tensor u), ⟨permute f.symm (permute e.symm (tensor u)), ?_, ?_⟩, ?_⟩
  · apply Factor.ray
    apply Factor.prod (fun i w => u i (e.symm (f.symm w) i))
    intro i
    obtain ⟨z,hz,he⟩ := hu i
    rw [← he]
    exact rayFactor hz (a := fun w => regroup j d Bool (e.symm (f.symm w) i))
      (fun l => Wire.bit (finProdFinEquiv (finProdFinEquiv (i,l.divNat),l.modNat)))
  · apply PiLp.ext; intro w; simp [permute, f]
  · apply PiLp.ext; intro w; simp [permute, e]

end Qubits

namespace Concentration
variable {T : Family A} {τ : Ket A} {q C : ℝ}

private theorem power_le {a b : ℝ} (hb : 0 ≤ b) (hC : 1 ≤ C)
    (h : ∀ n : ℕ, 0 < n → a ^ n ≤ C * b ^ n) : a ≤ b := by
  rcases hb.eq_or_lt with he | hb
  · simpa [← he] using h 1 (by decide)
  by_contra! hlt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C ((one_lt_div hb).mpr hlt)
  have hn' : 0 < n := Nat.pos_of_ne_zero fun he => by
    rw [he, pow_zero] at hn
    exact hn.not_ge hC
  rw [div_pow, lt_div_iff₀ (pow_pos hb _)] at hn
  exact hn.not_ge (h n hn')

private theorem copies_inner (u v : Ket A) :
    ⟪copies n u, copies n v⟫_ℂ = ⟪u, v⟫_ℂ ^ n := by
  simp only [copies, Products.tensor_inner, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem copies_norm_sq (v : Ket A) : ‖copies n v‖ ^ 2 = (‖v‖ ^ 2) ^ n := by
  simp only [EuclideanSpace.norm_sq_eq, copies, tensor, norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun a => ‖v a‖ ^ 2)]
  simp

/-- A uniform constant C disappears when the family is closed under tensor products. -/
theorem FidelityWithLoss.remove_loss (h : FidelityWithLoss T τ q C) (hC : 1 ≤ C)
    (hq : 0 ≤ q) (ht : ∀ n j, ∀ u : Fin n → Ket (Words j A),
      (∀ i, T j (u i)) → grouped T n j (tensor u)) : Fidelity T τ q := by
  intro j hj r v hv
  refine power_le (by positivity) hC (fun n hn => ?_)
  let e := regroup n j A
  have hr : RankLE (T (n*j)) (r^n) (permute e.symm (copies n v)) := by
    apply (hv.copies (ht n j)).map
    rintro _ ⟨s,hs,rfl⟩
    convert hs using 1
    apply PiLp.ext; intro w; simp [permute, e]
  have hi : ⟪copies (n*j) τ, permute e.symm (copies n v)⟫_ℂ =
      ⟪copies j τ,v⟫_ℂ ^ n := by
    rw [← copies_inner, ← regroup_copies, PiLp.inner_apply, PiLp.inner_apply]
    rw [← e.sum_comp (fun w => ⟪copies (n*j) τ w, permute e.symm (copies n v) w⟫_ℂ)]
    simp [permute, e]
  have hh := h _ (Nat.mul_pos hn hj) _ _ hr
  rw [hi, norm_pow, pow_right_comm, permute_sq, copies_norm_sq, Nat.cast_pow,
    Nat.mul_comm n j, pow_mul] at hh
  rw [mul_pow, mul_pow]
  exact hh.trans_eq (by ring)

end Concentration
end RankTransfer
