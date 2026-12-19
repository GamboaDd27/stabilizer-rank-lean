module

public import RankTransfer.NormalForm

/-!
Adding any number of computational zero ancillas preserves approximate
rank exactly. It also preserves the best squared stabilizer overlap.
The placement of the ancillas may be arbitrary.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace RankTransfer.Products
open Pauli Qubits Clifford
variable {m n l k : ℕ} {δ : ℝ}

theorem restriction_ray : RestrictionClosed Ray := by
  intro m k l e z v hv
  let p := e.symm.trans finSumFinEquiv
  convert slice_ray k l z _ (hv.wires p) using 1
  apply PiLp.ext
  intro w
  change v (joinIndex e Bool (w,z)) = v (Fin.append w z ∘ p)
  apply congrArg v.ofLp
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j <;> simp [joinIndex, p, Fin.append_left, Fin.append_right]

variable (e : Fin n ⊕ Fin l ≃ Fin m)

def pad : Q n →ₗ[ℂ] Q m where
  toFun a := par e a (ket (zeroWord l))
  map_add' _ _ := by apply PiLp.ext; intro; simp [par]; split <;> simp
  map_smul' _ _ := by apply PiLp.ext; intro; simp [par]

theorem pad_coord (a : Q n) (w : Bits m) :
    pad e a w = if (fun j => w (e (.inr j))) = zeroWord l then
      a (fun i => w (e (.inl i))) else 0 := by
  change _ * ket (zeroWord l) _ = _
  rw [ket_apply]
  split <;> simp

theorem pad_free (a : Q n) (h : Ray n a) : Ray m (pad e a) :=
  par_ray e h (.basis _)

theorem fix_pad (a : Q n) (z : Bits l) :
    fixRest e z (pad e a) = if z = zeroWord l then a else 0 := by
  apply PiLp.ext
  intro w
  change pad e a (joinIndex e Bool (w,z)) = _
  rw [pad_coord]
  by_cases h : z = zeroWord l <;> simp [joinIndex, h]

theorem pad_norm (a : Q n) : ‖pad e a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← fix_total e]
  simp [fix_pad, apply_ite, ite_pow]

theorem fix_le (a : Q m) (z : Bits l) : ‖fixRest e z a‖ ≤ ‖a‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← fix_total e]
  exact Finset.single_le_sum (fun i _ => sq_nonneg ‖fixRest e i a‖) (Finset.mem_univ z)

theorem chi_pad (a : Q n) (δ : ℝ) :
    chi (Ray m) δ (pad e a) = chi (Ray n) δ a := by
  unfold chi
  congr 1
  ext r
  change Approx _ _ _ _ ↔ Approx _ _ _ _
  constructor
  · rintro ⟨v,hv,he⟩
    refine ⟨_,hv.map _ (restriction_ray e (zeroWord l)), ?_⟩
    have hh := (fix_le e (pad e a - v) (zeroWord l)).trans he
    rw [map_sub, fix_pad, ite_eq_left rfl] at hh
    exact hh
  · rintro ⟨v,hv,he⟩
    exact ⟨_,hv.map _ (pad_free e), by rw [← map_sub, pad_norm]; exact he⟩

theorem pad_inner (a : Q n) (v : Q m) :
    ⟪v, pad e a⟫_ℂ = ⟪fixRest e (zeroWord l) v, a⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply,
    ← Equiv.sum_comp (joinIndex e Bool) (fun w => ⟪v w, pad e a w⟫_ℂ), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single (zeroWord l)]
  · change ⟪fixRest e (zeroWord l) v w, fixRest e (zeroWord l) (pad e a) w⟫_ℂ = _
    rw [fix_pad, ite_eq_left rfl]
  · intro z _ hz
    change ⟪fixRest e z v w, fixRest e z (pad e a) w⟫_ℂ = 0
    rw [fix_pad, ite_eq_right hz]
    simp
  · simp

private theorem overlap_le_gap (a v : Q n) (ha : ‖a‖ = 1) (hv : Ray n v) (hn : ‖v‖ ≤ 1) :
    ‖⟪v,a⟫_ℂ‖ ^ 2 ≤ 1 - gap a := by
  by_cases h : v = 0
  · obtain ⟨B,_,hb⟩ := nearest_basis a
    rw [h, ← hb, inner_zero_left, norm_zero, zero_pow (by decide)]
    exact sq_nonneg _
  let c : ℂ := ‖v‖
  have hc : ‖c‖ = ‖v‖ := by simp [c]
  have h₀ : c ≠ 0 := by simpa [c] using h
  let w := c⁻¹ • v
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul, norm_inv, ← hc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h₀)]
  have hgap : gap a ≤ 1 - ‖⟪w,a⟫_ℂ‖ ^ 2 := gap_le ha ⟨w,.scale _ hv,hw⟩
  have he : v = c • w := (smul_inv_smul₀ h₀ v).symm
  refine le_trans ?_ (show ‖⟪w,a⟫_ℂ‖^2 ≤ 1-gap a by linarith)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  conv_lhs => rw [he, inner_smul_left, norm_mul, RCLike.norm_conj, hc]
  exact mul_le_of_le_one_left (norm_nonneg _) hn

theorem gap_pad (a : Q n) (ha : ‖a‖ = 1) : gap (pad e a) = gap a := by
  apply le_antisymm
  · obtain ⟨B,hb,he⟩ := nearest_basis a
    have h := gap_le ((pad_norm e a).trans ha) ⟨_,pad_free e _ (hb (zeroWord n)),
      (pad_norm e _).trans (B.norm_eq_one _)⟩
    change _ ≤ 1 - ‖⟪pad e (B (zeroWord n)),pad e a⟫_ℂ‖ ^ 2 at h
    rw [pad_inner, fix_pad, ite_eq_left rfl, he, sub_sub_cancel] at h
    exact h
  · obtain ⟨B,hb,he⟩ := nearest_basis (pad e a)
    rw [pad_inner] at he
    have h := overlap_le_gap a _ ha (restriction_ray e (zeroWord l) _ (hb (zeroWord m)))
      ((fix_le e _ _).trans (B.norm_eq_one _).le)
    linarith

theorem chi_grouped (v : Q (m*k)) (δ : ℝ) :
    chi (blocks k m) δ (permute (regroup m k Bool) v) = chi (Ray (m*k)) δ v := by
  let p := regroup m k Bool
  have rev (z : Q (m*k)) : permute p.symm (permute p z) = z := by
    apply PiLp.ext; intro w; simp [permute]
  have hn {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (z : Ket B) :
      ‖permute e z‖ = ‖z‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (permute_sq e z)
  unfold chi
  congr 1
  ext r
  change Approx _ _ _ _ ↔ Approx _ _ _ _
  constructor
  · rintro ⟨a,ha,he⟩
    have hh := ha.map (permute p.symm) (T := Ray (m*k)) (by
      rintro _ ⟨b,hb,rfl⟩
      rw [rev]; exact hb)
    refine ⟨_,hh,?_⟩
    rw [← hn p.symm] at he
    rw [map_sub,rev] at he
    exact he
  · rintro ⟨a,ha,he⟩
    exact ⟨_,ha.map (permute p) (fun b hb => ⟨b,hb,rfl⟩),by
      rw [← map_sub, hn]; exact he⟩

end RankTransfer.Products
