module

public import RankTransfer.Equivalence

/-!
Selecting nonconsecutive factors of a product. Only closure of rays under
wire permutations followed by fixing computational outcomes is assumed.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Products

variable {A : Type} [Fintype A] {m k b l r : ℕ} {δ : ℝ} {S : Family A}

def joinIndex (e : Fin k ⊕ Fin l ≃ Fin m) (A : Type) :
    Words k A × Words l A ≃ Words m A :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr e (.refl _))

def fixRest (e : Fin k ⊕ Fin l ≃ Fin m) (z : Words l A) :
    Ket (Words m A) →ₗ[ℂ] Ket (Words k A) where
  toFun v := WithLp.toLp 2 fun a => v (joinIndex e A (a,z))
  map_add' _ _ := by apply PiLp.ext; intro; rfl
  map_smul' _ _ := by apply PiLp.ext; intro; rfl

def RestrictionClosed (S : Family A) : Prop :=
  ∀ {m k l : ℕ} (e : Fin k ⊕ Fin l ≃ Fin m) (z : Words l A) v,
    S m v → S k (fixRest e z v)

theorem fix_total (e : Fin k ⊕ Fin l ≃ Fin m) (v : Ket (Words m A)) :
    ∑ z, ‖fixRest e z v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact (joinIndex e A).sum_comp (fun a => ‖v a‖ ^ 2)

omit [Fintype A] in
theorem fix_tensor (e : Fin k ⊕ Fin l ≃ Fin m) (u : Fin m → Ket A) (z : Words l A) :
    fixRest e z (tensor u) =
      tensor (fun i => u (e (.inr i))) z • tensor (fun i => u (e (.inl i))) := by
  apply PiLp.ext
  intro w
  change (∏ i, u i (joinIndex e A (w,z) i)) =
    (∏ i, u (e (.inr i)) (z i)) * (∏ i, u (e (.inl i)) (w i))
  rw [← Equiv.prod_comp e (fun i => u i (joinIndex e A (w,z) i)),
    Fintype.prod_sum_type, mul_comm]
  simp [joinIndex]

/-- An arbitrary approximant can be restricted to a selected subproduct with
the same error budget, even if its atoms are entangled across the cut. -/
theorem select (e : Fin k ⊕ Fin l ≃ Fin m) {u : Fin m → Ket A}
    (hc : RestrictionClosed S) (hu : ∀ i, ‖u i‖ = 1)
    (ha : Approx (S m) r δ (tensor u)) :
    Approx (S k) r δ (tensor fun i => u (e (.inl i))) := by
  obtain ⟨v, hv, he⟩ := ha
  have hd := (norm_nonneg _).trans he
  let x := tensor (fun i => u (e (.inr i)))
  let t := tensor (fun i => u (e (.inl i)))
  have hx : ‖x‖ = 1 := tensor_unit (fun i => hu _)
  obtain ⟨z, hz, hzerr⟩ := good_slice (δ := δ)
    (fun z => ‖x z‖ ^ 2)
    (fun z => ‖fixRest e z (tensor u - v)‖ ^ 2)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (by rw [← EuclideanSpace.norm_sq_eq, hx, one_pow])
    (by rw [fix_total]; exact (sq_le_sq₀ (norm_nonneg _) hd).mpr he)
  let c := x z
  have hcn : c ≠ 0 := by
    intro h
    change 0 < ‖c‖ ^ 2 at hz
    simp [h] at hz
  refine ⟨c⁻¹ • fixRest e z v, (hv.map _ (hc e z)).scale _, ?_⟩
  rw [map_sub, fix_tensor] at hzerr
  have hrewrite : c • (t - c⁻¹ • fixRest e z v) = c • t - fixRest e z v := by
    rw [smul_sub, smul_inv_smul₀ hcn]
  change ‖c • t - fixRest e z v‖ ^ 2 ≤ ‖c‖ ^ 2 * δ ^ 2 at hzerr
  rw [← hrewrite, norm_smul, mul_pow] at hzerr
  exact (sq_le_sq₀ (norm_nonneg _) hd).mp (le_of_mul_le_mul_left hzerr hz)

/-- Make k groups of size b chosen from the positions in s. -/
theorem pack {u : Fin m → Ket A} (hu : ∀ i, ‖u i‖ = 1)
    (hc : RestrictionClosed S) (ha : Approx (S m) r δ (tensor u))
    (s : Finset (Fin m)) (hlen : k*b ≤ s.card) :
    ∃ x : Fin k → Fin b → Ket A, (∀ i j, ∃ a ∈ s, x i j = u a) ∧
      Approx (grouped S k b) r δ (tensor fun i => tensor (x i)) := by
  classical
  obtain ⟨t, hsub, hcard⟩ := Finset.exists_subset_card_eq hlen
  let left : Fin (k*b) ≃ ↥t := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let right := (Fintype.equivFin {a : Fin m // a ∉ t}).symm
  let e := (Equiv.sumCongr left right).trans (Equiv.sumCompl (fun a => a ∈ t))
  let f := fun a : Fin (k*b) => e (.inl a)
  let x := fun (i : Fin k) (j : Fin b) => u (f (finProdFinEquiv (i,j)))
  refine ⟨x, fun i j => ⟨_, hsub (left (finProdFinEquiv (i,j))).property, rfl⟩, ?_⟩
  obtain ⟨v,hv,he⟩ := select e hc hu ha
  let L := permute (regroup k b A)
  have hg : L (tensor (fun a => u (f a))) = tensor fun i => tensor (x i) := by
    apply PiLp.ext
    intro w
    change (∏ a, u (f a) (regroup k b A w a)) = ∏ i, ∏ j, x i j (w i j)
    rw [← Equiv.prod_comp finProdFinEquiv (fun a => u (f a) (regroup k b A w a)),
      Fintype.prod_prod_type]
    simp [regroup, x]
  refine ⟨L v, hv.map L (fun w hw => ⟨w, hw, rfl⟩), ?_⟩
  rw [← hg, ← map_sub]
  apply (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans he)).mp
  rw [permute_sq]
  exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans he)).mpr he

end RankTransfer.Products
