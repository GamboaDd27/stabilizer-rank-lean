module

public import RankTransfer.RegisterProduct

/-!
A preparation can be reversed both on its own register and with an
untouched leading qubit. Keeping the isometry also supplies a whole
orthonormal basis through the given stabilizer ray.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits.Clifford
open Pauli Complex Function
variable {n : ℕ} {g : Q n →ₗ[ℂ] Q n} {v : Q n}

theorem had_norm (i : Fin n) (v : Q n) : ‖had i v‖ = ‖v‖ := by
  let e : Bits n ≃ Bits n := (toggle_twice i).toPerm
  have h (w : Bits n) :
      ‖had i v w‖^2 + ‖had i v (e w)‖^2 = ‖v w‖^2 + ‖v (e w)‖^2 := by
    have hp := parallelogram_law_with_norm ℂ (v (update w i false)) (v (update w i true))
    change ‖H i v w‖ ^ 2 + ‖H i v (toggleAt i w)‖ ^ 2 =
      ‖v w‖ ^ 2 + ‖v (toggleAt i w)‖ ^ 2
    cases hw : w i <;>
      simp [H, toggleAt, signBit, hw, div_pow, Real.sq_sqrt, ← sub_eq_add_neg] <;>
      rw [← update_eq_self i w] <;> simp only [hw, update_idem] <;> linarith
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have he := Finset.sum_congr (rfl : (Finset.univ : Finset (Bits n)) = Finset.univ) (fun w _ => h w)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    e.sum_comp (fun w => ‖had i v w‖^2), e.sum_comp (fun w => ‖v w‖^2)] at he
  linarith

theorem Gate.norm (hg : Gate g) (v : Q n) : ‖g v‖ = ‖v‖ := by
  cases hg with
  | h i => exact had_norm i v
  | s i =>
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun w _ => ?_
    cases h : w i <;> simp [ph, phase, h]
  | @c i j h =>
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact permute_sq (ctrl_twice h).toPerm v
  | m x =>
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h (j : Fin n) : ‖signBit (x j) (w j)‖ = 1 := by
      unfold signBit; split <;> simp
    simp [mask, zmask, norm_prod, h]

theorem Gate.lift (hg : Gate g) {a b : Q n} (h : Ray (n+1) (join a b)) :
    Ray (n+1) (join (g a) (g b)) := by
  cases hg with
  | h i =>
    convert Ray.had i.succ h using 1
    apply PiLp.ext; intro w
    obtain ⟨⟨t,z⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective w
    cases t <;> simp [join, had, H, ← Fin.cons_update]
  | s i =>
    convert Ray.s i.succ h using 1
    apply PiLp.ext; intro w
    simp [join, ph, phase, Fin.tail_def, mul_ite]
  | @c i j hn =>
    convert Ray.cnot ((Fin.succ_injective _).ne hn) h using 1
    apply PiLp.ext; intro w
    obtain ⟨⟨t,z⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective w
    cases t <;> simp [join, ctrl, cx, ← Fin.cons_update]
  | m x =>
    convert Ray.mask (Fin.cons false x) h using 1
    apply PiLp.ext; intro w
    simp [join, mask, zmask, Fin.prod_univ_succ, Fin.tail_def, signBit, mul_ite]

structure Preserves (U : Q n ≃ₗᵢ[ℂ] Q n) : Prop where
  ray : ∀ a, Ray n a ↔ Ray n (U a)
  lift : ∀ a b, Ray (n+1) (join a b) ↔ Ray (n+1) (join (U a) (U b))

def Gate.unitary (hg : Gate g) : Q n ≃ₗᵢ[ℂ] Q n :=
  let L : Q n →ₗᵢ[ℂ] Q n := ⟨g, hg.norm⟩
  LinearIsometryEquiv.ofSurjective L (LinearMap.injective_iff_surjective.mp
    (show Injective g from L.injective))

theorem Gate.preserves (hg : Gate g) : Preserves hg.unitary := by
  constructor
  · intro a
    change Ray n a ↔ Ray n (g a)
    refine ⟨hg.ray, fun h => ?_⟩
    cases hg with
    | h i => simpa only [had_twice] using (Gate.h i).ray h
    | s i => simpa only [ph_four] using (Gate.s i).ray ((Gate.s i).ray ((Gate.s i).ray h))
    | c e => simpa only [ctrl_inv e] using (Gate.c e).ray h
    | m x => simpa only [mask_inv] using (Gate.m x).ray h
  · intro a b
    change Ray (n+1) (join a b) ↔ Ray (n+1) (join (g a) (g b))
    refine ⟨hg.lift, fun h => ?_⟩
    cases hg with
    | h i => simpa only [had_twice] using (Gate.h i).lift h
    | s i => simpa only [ph_four] using (Gate.s i).lift ((Gate.s i).lift ((Gate.s i).lift h))
    | c e => simpa only [ctrl_inv e] using (Gate.c e).lift h
    | m x => simpa only [mask_inv] using (Gate.m x).lift h

def Prepared (v : Q n) : Prop :=
  ∃ (U : Q n ≃ₗᵢ[ℂ] Q n) (c : ℂ), Preserves U ∧ v = c • U (ket (zeroWord n))

theorem Prepared.gate (h : Prepared v) (hg : Gate g) : Prepared (g v) := by
  obtain ⟨U,c,p,rfl⟩ := h
  refine ⟨U.trans hg.unitary, c, ⟨fun a => (p.ray a).trans (hg.preserves.ray _),
    fun a b => (p.lift a b).trans (hg.preserves.lift _ _)⟩, ?_⟩
  exact map_smul _ _ _

theorem prepare_basis (x : Bits n) : Prepared (ket x) := by
  by_cases h : x = zeroWord n
  · subst x
    exact ⟨LinearIsometryEquiv.refl ℂ _, 1, ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩,
      (one_smul _ _).symm⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have ht : x i = true := by simpa [zeroWord] using hi
  have hlt : differences (toggleAt i x) (zeroWord n) ⊂ differences x (zeroWord n) := by
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨i, ?_, ?_⟩
    · intro j hj
      by_cases e : j = i
      · subst j; simp [differences, hi]
      · have hn := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa only [toggleAt, update_of_ne e] using hn⟩
    · simp [differences, hi]
    · simp [differences, toggleAt, zeroWord, ht]
  have p := prepare_basis (toggleAt i x)
  have hp := (((p.gate (.h i)).gate (.s i)).gate (.s i)).gate (.h i)
  rw [← z_ph, had_z, had_twice, x_ket, toggle_twice i x] at hp
  exact hp
termination_by (differences x (zeroWord n)).card
decreasing_by exact Finset.card_lt_card hlt

theorem prepare (h : Ray n v) : Prepared v := by
  induction h with
  | basis x => exact prepare_basis x
  | scale a _ ih =>
    obtain ⟨U,c,p,rfl⟩ := ih
    exact ⟨U, a*c,p,smul_smul _ _ _⟩
  | had i _ ih => exact ih.gate (.h i)
  | s i _ ih => exact ih.gate (.s i)
  | cnot e _ ih => exact ih.gate (.c e)
  | mask x _ ih => exact ih.gate (.m x)

end RankTransfer.Qubits.Clifford
