module

public import RankTransfer.StabilizerInstrument

/-!
Pauli words with their fourth-root phases. We use the orbit relation on
vectors, so pulling a word through a Clifford does not require choosing
canonical representatives of Pauli operators.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits
open Pauli Complex Function
variable {n : ℕ} {a b : Q n}

namespace Clifford

def had (i : Fin n) : Q n →ₗ[ℂ] Q n where
  toFun := H i
  map_add' _ _ := by apply PiLp.ext; intro; simp [H]; ring
  map_smul' _ _ := by apply PiLp.ext; intro; simp [H]; ring

def ph (i : Fin n) : Q n →ₗ[ℂ] Q n where
  toFun := phase i
  map_add' _ _ := by apply PiLp.ext; intro; simp [phase, mul_add]
  map_smul' _ _ := by apply PiLp.ext; intro; simp [phase, mul_left_comm]

def ctrl (i j : Fin n) : Q n →ₗ[ℂ] Q n where
  toFun := cx i j
  map_add' _ _ := by apply PiLp.ext; intro; rfl
  map_smul' _ _ := by apply PiLp.ext; intro; rfl

def mask (x : Bits n) : Q n →ₗ[ℂ] Q n where
  toFun := zmask x
  map_add' _ _ := by apply PiLp.ext; intro; simp [zmask, mul_add]
  map_smul' _ _ := by apply PiLp.ext; intro; simp [zmask, mul_left_comm]

def toggleAt (i : Fin n) (w : Bits n) := update w i (!(w i))
def controlled (i j : Fin n) (w : Bits n) := update w j (w i ^^ w j)

def X (i : Fin n) : Q n →ₗ[ℂ] Q n where
  toFun v := WithLp.toLp 2 fun w => v (toggleAt i w)
  map_add' _ _ := by apply PiLp.ext; intro; rfl
  map_smul' _ _ := by apply PiLp.ext; intro; rfl

def Z (i : Fin n) : Q n →ₗ[ℂ] Q n where
  toFun v := WithLp.toLp 2 fun w => signBit true (w i) * v w
  map_add' _ _ := by apply PiLp.ext; intro; simp [mul_add]
  map_smul' _ _ := by apply PiLp.ext; intro; simp [mul_left_comm]

theorem toggle_twice (i : Fin n) : Involutive (toggleAt i) := by
  intro w
  simp [toggleAt]

theorem ctrl_twice {i j : Fin n} (h : i ≠ j) : Involutive (controlled i j) := by
  intro w
  simp [controlled, update_of_ne h]

theorem had_twice (i : Fin n) (v : Q n) : had i (had i v) = v := by
  have hr : (↑(Real.sqrt 2) : ℂ)^2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num), ofReal_ofNat]
  have hn : (↑(Real.sqrt 2) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  apply PiLp.ext
  intro w
  change H i (H i v) w = _
  cases h : w i <;>
    simp [H, signBit, h] <;> rw [← h, update_eq_self] <;> field_simp <;> rw [hr] <;> ring

theorem ph_four (i : Fin n) (v : Q n) : ph i (ph i (ph i (ph i v))) = v := by
  apply PiLp.ext
  intro w
  cases h : w i <;> simp [ph, phase, h, ← mul_assoc, I_mul_I]

theorem ctrl_inv {i j : Fin n} (h : i ≠ j) (v : Q n) : ctrl i j (ctrl i j v) = v := by
  apply PiLp.ext
  intro w
  exact congrArg v.ofLp (ctrl_twice h w)

theorem mask_inv (x : Bits n) (v : Q n) : mask x (mask x v) = v := by
  apply PiLp.ext
  intro w
  have h (i : Fin n) : signBit (x i) (w i) * signBit (x i) (w i) = 1 := by
    unfold signBit; split <;> simp
  simp [mask, zmask, ← mul_assoc, ← Finset.prod_mul_distrib, h]

theorem z_ph (i : Fin n) (v : Q n) : Z i v = ph i (ph i v) := by
  apply PiLp.ext
  intro w
  cases h : w i <;> simp [Z, ph, phase, h, signBit, ← mul_assoc, I_mul_I]

theorem had_z (i : Fin n) (v : Q n) : had i (Z i v) = X i (had i v) := by
  apply PiLp.ext
  intro w
  cases h : w i <;> simp [had, H, Z, X, toggleAt, signBit, h]

inductive Gate : (Q n →ₗ[ℂ] Q n) → Prop where
  | h (i : Fin n) : Gate (had i)
  | s (i : Fin n) : Gate (ph i)
  | c {i j : Fin n} : i ≠ j → Gate (ctrl i j)
  | m (x : Bits n) : Gate (mask x)

theorem Gate.ray {g : Q n →ₗ[ℂ] Q n} (hg : Gate g) (h : Ray n a) : Ray n (g a) := by
  cases hg with
  | h i => exact .had i h
  | s i => exact .s i h
  | c ij => exact .cnot ij h
  | m x => exact .mask x h

inductive Orbit (a : Q n) : Q n → Prop where
  | refl : Orbit a a
  | x {v : Q n} (i : Fin n) : Orbit a v → Orbit a (X i v)
  | z {v : Q n} (i : Fin n) : Orbit a v → Orbit a (Z i v)
  | phaseI {v : Q n} : Orbit a v → Orbit a (I • v)

theorem Orbit.neg (h : Orbit a b) : Orbit a (-b) := by
  simpa [smul_smul, I_mul_I] using h.phaseI.phaseI

theorem Orbit.smul (h : Orbit a b) (c : ℂ) : Orbit (c • a) (c • b) := by
  induction h with
  | refl => exact .refl
  | x i _ ih => rw [← map_smul]; exact ih.x i
  | z i _ ih => rw [← map_smul]; exact ih.z i
  | phaseI _ ih => rw [smul_comm]; exact ih.phaseI

theorem Orbit.ray (p : Orbit a b) (h : Ray n a) : Ray n b := by
  induction p with
  | refl => exact h
  | @x v i _ ih =>
    rw [← had_twice i v, ← had_z, z_ph]
    exact .had _ (.s _ (.s _ (.had _ ih)))
  | z i _ ih => rw [z_ph]; exact .s _ (.s _ ih)
  | phaseI _ ih => exact .scale _ ih

theorem Orbit.had_map (p : Orbit a b) (i : Fin n) : Orbit (had i a) (had i b) := by
  induction p with
  | refl => exact .refl
  | @x v j _ ih =>
    by_cases h : i = j
    · subst j
      rw [show had i (X i v) = Z i (had i v) by
        rw [← had_twice i v, ← had_z, had_twice, had_twice]]
      exact ih.z i
    · convert ih.x j using 1
      apply PiLp.ext
      intro w
      simp [had, H, X, toggleAt, update_of_ne h, update_of_ne (Ne.symm h), update_comm h]
  | @z v j _ ih =>
    by_cases h : i = j
    · subst j; rw [had_z]; exact ih.x i
    · convert ih.z j using 1
      apply PiLp.ext
      intro w
      simp [had, H, Z, update_of_ne (Ne.symm h)]
      ring
  | phaseI _ ih => rw [map_smul]; exact ih.phaseI

theorem Orbit.ph_map (p : Orbit a b) (i : Fin n) : Orbit (ph i a) (ph i b) := by
  induction p with
  | refl => exact .refl
  | @x v j _ ih =>
    by_cases h : i = j
    · subst j
      convert ((ih.z i).x i).phaseI using 1
      apply PiLp.ext
      intro w
      cases he : w i <;> simp [ph, phase, X, Z, toggleAt, signBit, he, ← mul_assoc, I_mul_I]
    · convert ih.x j using 1
      apply PiLp.ext
      intro w
      simp [ph, phase, X, toggleAt, update_of_ne h]
  | z j _ ih =>
    convert ih.z j using 1
    apply PiLp.ext
    intro w
    simp [Z, ph, phase, mul_left_comm]
  | phaseI _ ih => rw [map_smul]; exact ih.phaseI

theorem Orbit.ctrl_map (p : Orbit a b) {i j : Fin n} (h : i ≠ j) :
    Orbit (ctrl i j a) (ctrl i j b) := by
  induction p with
  | refl => exact .refl
  | @x v k _ ih =>
    by_cases hi : k = i
    · subst k
      convert (ih.x i).x j using 1
      apply PiLp.ext
      intro w
      simp [ctrl, cx, X, toggleAt, update_of_ne h, update_of_ne h.symm, update_comm h]
    by_cases hj : k = j
    · subst k
      convert ih.x j using 1
      apply PiLp.ext
      intro w
      simp [ctrl, cx, X, toggleAt, update_of_ne h]
    convert ih.x k using 1
    apply PiLp.ext
    intro w
    simp [ctrl, cx, X, toggleAt, update_of_ne (Ne.symm hi), update_of_ne (Ne.symm hj),
      update_of_ne hj, update_comm hj]
  | @z v k _ ih =>
    by_cases hj : k = j
    · subst k
      convert (ih.z i).z j using 1
      apply PiLp.ext
      intro w
      cases h₁ : w i <;> cases h₂ : w j <;> simp [ctrl, cx, Z, signBit, h₁, h₂]
    convert ih.z k using 1
    apply PiLp.ext
    intro w
    simp [ctrl, cx, Z, update_of_ne hj]
  | phaseI _ ih => rw [map_smul]; exact ih.phaseI

theorem Orbit.mask_map (p : Orbit a b) (r : Bits n) :
    Orbit (mask r a) (mask r b) := by
  induction p with
  | refl => exact .refl
  | @x v i _ ih =>
    have e : mask r (X i v) = signBit true (r i) • X i (mask r v) := by
      apply PiLp.ext
      intro w
      have hp : (∏ j ∈ Finset.univ.erase i, signBit (r j) (toggleAt i w j)) =
          ∏ j ∈ Finset.univ.erase i, signBit (r j) (w j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [toggleAt, update_of_ne (Finset.mem_erase.mp hj).1]
      change (∏ j, signBit (r j) (w j)) * v (toggleAt i w) =
        signBit true (r i) * ((∏ j, signBit (r j) (toggleAt i w j)) * v (toggleAt i w))
      rw [← Finset.mul_prod_erase _ (fun j => signBit (r j) (w j)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (fun j => signBit (r j) (toggleAt i w j)) (Finset.mem_univ i), hp]
      have h₁ := update_self i (!(w i)) w
      change toggleAt i w i = _ at h₁
      rw [h₁]
      cases ha : r i <;> cases hb : w i <;> simp [signBit]
    rw [e]
    cases h : r i
    · simpa [signBit] using ih.x i
    · simpa [signBit] using (ih.x i).neg
  | z i _ ih =>
    convert ih.z i using 1
    apply PiLp.ext
    intro w
    simp [mask, zmask, Z, mul_left_comm]
  | phaseI _ ih => rw [map_smul]; exact ih.phaseI

theorem Orbit.map {g : Q n →ₗ[ℂ] Q n} (p : Orbit a b) (hg : Gate g) :
    Orbit (g a) (g b) := by
  cases hg with
  | h i => exact p.had_map i
  | s i => exact p.ph_map i
  | c h => exact p.ctrl_map h
  | m x => exact p.mask_map x

theorem Gate.pull {g : Q n →ₗ[ℂ] Q n} (hg : Gate g) (p : Orbit (g a) b) :
    ∃ d, Orbit a d ∧ g d = b := by
  cases hg with
  | h i =>
    refine ⟨had i b, ?_, had_twice i b⟩
    simpa only [had_twice] using p.had_map i
  | s i =>
    refine ⟨_, ?_, ph_four i b⟩
    simpa only [ph_four] using ((p.ph_map i).ph_map i).ph_map i
  | @c i j h =>
    refine ⟨_, ?_, ctrl_inv h b⟩
    simpa only [ctrl_inv h] using p.ctrl_map h
  | m x =>
    refine ⟨_, ?_, mask_inv x b⟩
    simpa only [mask_inv] using p.mask_map x

end Clifford
end RankTransfer.Qubits
