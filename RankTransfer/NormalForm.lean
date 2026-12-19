module

public import RankTransfer.RaySupport
public import RankTransfer.CliffordBasis
public import RankTransfer.Truncation

/-!
Structural laws for the concrete cone. We use a recursive two-row
description and reversible preparations. No classification theorem
about stabilizers is an input.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace RankTransfer.Qubits
open Pauli Clifford Products
variable {n : ℕ}

/-- A reversible preparation of the origin up to a complex scalar. -/
theorem ray_iff_prepared (v : Q n) : Ray n v ↔ Prepared v := by
  refine ⟨prepare, ?_⟩
  rintro ⟨U,c,p,rfl⟩
  exact .scale _ ((p.ray _).mp (.basis _))

theorem pauli_laws : Laws Ray where
  zero := zero_ray
  flat _ _ h := ray_flat h
  size _ _ h := ray_size h
  prepend _ a h := prepend a h true
  product _ := product_one
  copyBit _ := copy_bit
  normalize := by
    intro n a ha hn
    obtain ⟨U,c,p,rfl⟩ := prepare ha
    have hc : c ≠ 0 := by intro h; simp [h] at hn
    refine ⟨U.symm.toLinearEquiv, ?_, ?_, ?_, ?_⟩
    · intro v
      simpa using (p.ray (U.symm v)).symm
    · intro v w
      simpa using (p.lift (U.symm v) (U.symm w)).symm
    · change U.symm (c • U (ket (zeroWord n))) (zeroWord n) ≠ 0
      rw [map_smul, U.symm_apply_apply, PiLp.smul_apply, ket_apply]
      simp [hc]
    · intro z hz
      change U.symm (c • U (ket (zeroWord n))) z = _
      rw [map_smul, U.symm_apply_apply, PiLp.smul_apply, ket_apply]
      simp [hz]

/-- Amplitudes up to a common scalar come from a finite alphabet.
    Normalization fixes the modulus of that scalar, so the possible
    squared overlaps form a finite set even with arbitrary global phase. -/
theorem finite_overlaps (x : Q n) :
    (Set.range (fun s : UnitRay n => ‖⟪s.val, x⟫_ℂ‖ ^ 2)).Finite := by
  let f := fun r : Bits n → ↥alphabet => (‖pattern r‖⁻¹ * ‖⟪pattern r,x⟫_ℂ‖)^2
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨⟨v,hv,h₁⟩,rfl⟩
  obtain ⟨r,c,rfl⟩ := finite_patterns hv
  rw [norm_smul] at h₁
  have he : ‖c‖ = ‖pattern r‖⁻¹ := eq_inv_of_mul_eq_one_left h₁
  refine ⟨r, ?_⟩
  change _ = ‖⟪c • pattern r, x⟫_ℂ‖ ^ 2
  rw [inner_smul_left, norm_mul, RCLike.norm_conj, he]

theorem nearest_basis (x : Q n) :
    ∃ B : LocalBasis n, (∀ z, Ray n (B z)) ∧
      ‖⟪B (zeroWord n), x⟫_ℂ‖ ^ 2 = 1 - gap x := by
  let B := EuclideanSpace.basisFun (Bits n) ℂ
  let t : UnitRay n := ⟨_, Ray.basis (zeroWord n), B.norm_eq_one _⟩
  obtain ⟨⟨v,hv,hu⟩,hmax⟩ := (finite_overlaps x).isCompact.sSup_mem ⟨_,t,rfl⟩
  obtain ⟨U,c,p,rfl⟩ := prepare hv
  have hn : ‖c‖ = 1 := by
    rw [norm_smul, U.norm_map, show ‖ket (zeroWord n)‖ = 1 from B.norm_eq_one _, mul_one] at hu
    exact hu
  refine ⟨B.map U, fun z => ?_, ?_⟩
  · rw [OrthonormalBasis.map_apply]
    exact (p.ray _).mp (.basis z)
  · rw [gap, sub_sub_cancel, OrthonormalBasis.map_apply]
    change ‖⟪c • U (ket (zeroWord n)), x⟫_ℂ‖ ^ 2 = _ at hmax
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, hn, one_mul] at hmax
    exact hmax

theorem basis_laws (d : ℕ) : BasisLaws d where
  nearest x _ := nearest_basis x
  product := product_blocks

/-- A recursive normal form independent of the Ray predicate. At a
    branching wire the second row is a Pauli translate of the first,
    with its relative fourth-root phase retained by Orbit. -/
inductive RowForm : {n : ℕ} → Q n → Prop where
  | scalar (a : Q 0) : RowForm a
  | left {n : ℕ} {a : Q n} : RowForm a → RowForm (join a 0)
  | right {n : ℕ} {b : Q n} : RowForm b → RowForm (join 0 b)
  | branch {n : ℕ} {a b : Q n} : RowForm a → Orbit a b → RowForm (join a b)

private theorem conditional_x {a b : Q n} (i : Fin n) (h : Ray (n+1) (join a b)) :
    Ray (n+1) (join a (X i b)) := by
  convert Ray.cnot (Ne.symm (Fin.succ_ne_zero i)) h using 1
  apply PiLp.ext; intro w
  obtain ⟨⟨t,z⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective w
  cases t <;> simp [join, cx, X, toggleAt, ← Fin.cons_update]

private theorem conditional_pauli {a b : Q n} (ha : Ray n a) (p : Orbit a b) :
    Ray (n+1) (join a b) := by
  induction p with
  | refl =>
    have h : Ray (n+1) (join a 0) := prepend a ha false
    have hn : (↑(Real.sqrt 2) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
    convert Ray.scale (↑(Real.sqrt 2) : ℂ) (Ray.had 0 h) using 1
    apply PiLp.ext; intro w
    obtain ⟨⟨t,z⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective w
    cases t <;> simp [join, H, mul_div_cancel₀ _ hn]
  | x i _ ih => exact conditional_x i ih
  | @z v i _ ih =>
    have hh := (Gate.h i).lift (conditional_x i ((Gate.h i).lift ih))
    rw [← had_z, had_twice, had_twice] at hh
    exact hh
  | phaseI _ ih =>
    convert Ray.s 0 ih using 1
    apply PiLp.ext; intro w
    cases he : w 0 <;> simp [join, phase, he]

theorem ray_iff_row_form (v : Q n) : Ray n v ↔ RowForm v := by
  constructor
  · intro h
    induction n with
    | zero => exact .scalar _
    | succ n ih =>
      have hl := linked_rows h
      rw [← join_rows v]
      generalize row v false = a, row v true = b at hl ⊢
      cases hl with
      | left ha => exact .left (ih _ ha)
      | right hb => exact .right (ih _ hb)
      | both ha p => exact .branch (ih _ ha) p
  · intro h
    induction h with
    | scalar a =>
      convert Ray.scale (a (zeroWord 0)) (Ray.basis (zeroWord 0)) using 1
      apply PiLp.ext; intro w
      simp [Subsingleton.elim w (zeroWord 0)]
    | left _ ih => exact prepend _ ih false
    | right _ ih => exact prepend _ ih true
    | branch _ p ih => exact conditional_pauli ih p

end RankTransfer.Qubits
