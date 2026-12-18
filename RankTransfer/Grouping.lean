module

public import RankTransfer.Rate
/-!
Grouping copies and removing the leftover ones. No product hypothesis is made on
the approximating vector or on any atom in its decomposition.
-/
@[expose] public section
noncomputable section
namespace RankTransfer
variable {A : Type} [Fintype A] {n l b k r : ℕ} {δ : ℝ}

abbrev Family (A : Type) := ∀ m : ℕ, Ket (Words m A) → Prop

def slice (z : Words l A) : Ket (Words (n + l) A) →ₗ[ℂ] Ket (Words n A) where
  toFun v := WithLp.toLp 2 fun w => v (Fin.append w z)
  map_add' _ _ := by apply PiLp.ext; intro; rfl
  map_smul' _ _ := by apply PiLp.ext; intro; rfl

theorem slice_total (v : Ket (Words (n + l) A)) :
    ∑ z : Words l A, ‖slice (n := n) z v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact (Fin.appendEquiv n l).sum_comp (fun a => ‖v a‖ ^ 2)

omit [Fintype A] in
theorem slice_copies (v : Ket A) (z : Words l A) :
    slice (n := n) z (copies (n + l) v) = copies l v z • copies n v := by
  apply PiLp.ext
  intro w
  change (∏ i, v (Fin.append w z i)) = (∏ i, v (z i)) * (∏ i, v (w i))
  rw [Fin.prod_univ_add, mul_comm]
  simp [Fin.append_left, Fin.append_right]

def SliceClosed (S : Family A) : Prop :=
  ∀ n l (z : Words l A) v, S (n+l) v → S n (slice z v)

/-- Select a nonzero residual coordinate with small relative error. -/
theorem good_slice {I : Type} [Fintype I] (w e : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, 0 ≤ e i)
    (hw1 : ∑ i, w i = 1) (hs : ∑ i, e i ≤ δ ^ 2) :
    ∃ i, 0 < w i ∧ e i ≤ w i * δ ^ 2 := by
  classical
  by_contra h
  have hlt (i : I) (hi : 0 < w i) : w i * δ ^ 2 < e i :=
    lt_of_not_ge fun hle => h ⟨i, hi, hle⟩
  have hle (i : I) : w i * δ ^ 2 ≤ e i := by
    rcases (hw i).eq_or_lt with h0 | hp
    · simpa [← h0] using he i
    · exact (hlt i hp).le
  obtain ⟨i, hi, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, w i ≠ 0 by simp [hw1])
  have hc := Finset.sum_lt_sum (fun i _ => hle i) ⟨i, hi, hlt i ((hw i).lt_of_ne (Ne.symm hn))⟩
  rw [← Finset.sum_mul, hw1, one_mul] at hc
  exact hc.not_ge hs

theorem Approx.discard {S : Family A} {x : Ket A} (hc : SliceClosed S)
    (hx : ‖x‖ = 1) (ha : Approx (S (n+l)) r δ (copies (n+l) x)) :
    Approx (S n) r δ (copies n x) := by
  obtain ⟨v, hv, he⟩ := ha
  have hd := (norm_nonneg _).trans he
  obtain ⟨z, hz, hzerr⟩ := good_slice (δ := δ)
    (fun z => ‖copies l x z‖ ^ 2)
    (fun z => ‖slice (n := n) z (copies (n+l) x - v)‖ ^ 2)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (by rw [← EuclideanSpace.norm_sq_eq, copies_unit hx, one_pow])
    (by rw [slice_total]; exact (sq_le_sq₀ (norm_nonneg _) hd).mpr he)
  let c := copies l x z
  have hcn : c ≠ 0 := by
    intro h
    change 0 < ‖c‖ ^ 2 at hz
    simp [h] at hz
  obtain ⟨s, hs, hmem⟩ := hv.map (slice z) (hc n l z)
  refine ⟨c⁻¹ • slice z v, ⟨s, hs, Submodule.smul_mem _ _ hmem⟩, ?_⟩
  rw [map_sub, slice_copies] at hzerr
  have hrewrite : c • (copies n x - c⁻¹ • slice z v) = c • copies n x - slice z v := by
    rw [smul_sub, smul_inv_smul₀ hcn]
  change ‖c • copies n x - slice z v‖ ^ 2 ≤ ‖c‖ ^ 2 * δ ^ 2 at hzerr
  rw [← hrewrite, norm_smul, mul_pow] at hzerr
  exact (sq_le_sq₀ (norm_nonneg _) hd).mp (le_of_mul_le_mul_left hzerr hz)

def regroup (k b : ℕ) (A : Type) : Words k (Words b A) ≃ Words (k*b) A :=
  (Equiv.curry (Fin k) (Fin b) A).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl A))

omit [Fintype A] in
theorem regroup_copies (x : Ket A) :
    permute (regroup k b A) (copies (k*b) x) = copies k (copies b x) := by
  apply PiLp.ext
  intro w
  change (∏ i, x (regroup k b A w i)) = ∏ i, ∏ j, x (w i j)
  rw [← Equiv.prod_comp finProdFinEquiv (fun i => x (regroup k b A w i)),
    Fintype.prod_prod_type]
  simp [regroup]

def grouped (S : Family A) (k b : ℕ) (v : Ket (Words k (Words b A))) : Prop :=
  ∃ s, S (k*b) s ∧ permute (regroup k b A) s = v

theorem Approx.group {S : Family A} {x : Ket A}
    (ha : Approx (S (k*b)) r δ (copies (k*b) x)) :
    Approx (grouped S k b) r δ (copies k (copies b x)) := by
  obtain ⟨v, hv, he⟩ := ha
  let L := permute (regroup k b A)
  refine ⟨L v, hv.map L (fun s hs => ⟨s, hs, rfl⟩), ?_⟩
  rw [← regroup_copies, ← map_sub]
  apply (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans he)).mp
  rw [permute_sq]
  exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans he)).mpr he

end RankTransfer

