module

public import RankTransfer.PauliOrbit

/-!
The two-point calculation underlying computational slicing. A sum of
two basis vectors with relative phase in {1, i, -1, -i} is a ray.
CNOTs reduce the Hamming distance until just one wire differs.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits.Clifford
open Pauli Function Complex
variable {n : ℕ} {x y : Bits n} {v : Q n} {c : ℂ}

abbrev ket (x : Bits n) : Q n := EuclideanSpace.basisFun (Bits n) ℂ x

theorem ket_apply (x w : Bits n) : ket x w = if w = x then 1 else 0 := by
  simp [ket, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply, eq_comm]

theorem x_ket (i : Fin n) (x : Bits n) : X i (ket x) = ket (toggleAt i x) := by
  apply PiLp.ext
  intro w
  change ket x (toggleAt i w) = _
  simp only [ket_apply, (toggle_twice i).eq_iff]

theorem c_ket {i j : Fin n} (h : i ≠ j) (x : Bits n) :
    ctrl i j (ket x) = ket (controlled i j x) := by
  apply PiLp.ext
  intro w
  change ket x (controlled i j w) = _
  simp only [ket_apply, (ctrl_twice h).eq_iff]

theorem z_ket (i : Fin n) (x : Bits n) :
    Z i (ket x) = signBit true (x i) • ket x := by
  apply PiLp.ext
  intro w
  change signBit true (w i) * ket x w = signBit true (x i) * ket x w
  rw [ket_apply]; by_cases h : w = x <;> simp [h]

theorem s_ket (i : Fin n) (x : Bits n) :
    ph i (ket x) = (if x i then I else 1) • ket x := by
  apply PiLp.ext
  intro w
  change (if w i then I else 1) * ket x w = (if x i then I else 1) * ket x w
  rw [ket_apply]; by_cases h : w = x <;> simp [h]

def Fourth (c : ℂ) := c = 1 ∨ c = -1 ∨ c = I ∨ c = -I

theorem Fourth.neg (hc : Fourth c) : Fourth (-c) := by
  rcases hc with rfl | rfl | rfl | rfl <;> simp [Fourth]

theorem Fourth.times (hc : Fourth c) : Fourth (I*c) := by
  rcases hc with rfl | rfl | rfl | rfl <;> simp [Fourth, I_mul_I]

theorem Orbit.basis (h : Orbit (ket x) v) : ∃ y c, Fourth c ∧ v = c • ket y := by
  induction h with
  | refl => exact ⟨x, 1, Or.inl rfl, (one_smul _ _).symm⟩
  | x i _ ih =>
    obtain ⟨y,c,hc,rfl⟩ := ih
    exact ⟨_, c, hc, by rw [map_smul, x_ket]⟩
  | z i _ ih =>
    obtain ⟨y,c,hc,rfl⟩ := ih
    rw [map_smul, z_ket, smul_smul]
    refine ⟨y, _, ?_, rfl⟩
    cases he : y i
    · simpa [signBit] using hc
    · simpa [signBit] using hc.neg
  | phaseI _ ih =>
    obtain ⟨y,c,hc,rfl⟩ := ih
    exact ⟨y, I*c, hc.times, by rw [smul_smul]⟩

theorem adjacent_plus (i : Fin n) (hi : x i ≠ y i)
    (he : ∀ j, j ≠ i → x j = y j) : Ray n (ket x + ket y) := by
  let z := update x i false
  have hxy (w : Bits n) : update w i false = z ↔ w = x ∨ w = y := by
    rw [update_eq_iff]
    simp only [z, update_self, true_and]
    constructor
    · intro h
      have hh (j : Fin n) (hj : j ≠ i) : w j = x j := (h j hj).trans (update_of_ne hj _ _)
      by_cases h₀ : w i = x i
      · left; funext j; by_cases hj : j = i
        · exact hj.symm ▸ h₀
        · exact hh j hj
      · right; funext j; by_cases hj : j = i
        · subst j
          revert h₀ hi
          cases w i <;> cases x i <;> cases y i <;> simp
        · exact (hh j hj).trans (he j hj)
    · rintro (rfl | rfl) j hj <;> simp [update_of_ne hj, he j hj]
  have ht (w : Bits n) : update w i true ≠ z := by simp [z, update_eq_iff]
  have hn : (↑(Real.sqrt 2) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  have hne : x ≠ y := fun h => hi (congrFun h i)
  convert Ray.scale (↑(Real.sqrt 2) : ℂ) (Ray.had i (Ray.basis z)) using 1
  apply PiLp.ext
  intro w
  change ket x w + ket y w = (↑(Real.sqrt 2) : ℂ) * H i (ket z) w
  simp only [H, WithLp.ofLp_toLp, ket_apply, ht, ite_false, mul_zero, add_zero, hxy,
    mul_div_cancel₀ _ hn]
  by_cases hx : w = x
  · subst w; simp [hne]
  · simp [hx]

def differences (x y : Bits n) := Finset.univ.filter (fun i => x i ≠ y i)

theorem plus (x y : Bits n) : Ray n (ket x + ket y) := by
  by_cases h : x = y
  · subst y
    simpa only [two_smul] using Ray.scale (2 : ℂ) (Ray.basis x)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  by_cases he : ∀ j, j ≠ i → x j = y j
  · exact adjacent_plus i hi he
  push Not at he
  obtain ⟨j,hj,hxy⟩ := he
  have hlt : differences (controlled i j x) (controlled i j y) ⊂ differences x y := by
    have ht : (x i ^^ x j) = (y i ^^ y j) := by
      revert hi hxy
      cases x i <;> cases x j <;> cases y i <;> cases y j <;> simp
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨j, ?_, ?_⟩
    · intro l hl
      by_cases e : l = j
      · subst l; simp [differences, hxy]
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hn : controlled i j x l ≠ controlled i j y l := (Finset.mem_filter.mp hl).2
        simpa only [controlled, update_of_ne e] using hn
    · simp [differences, hxy]
    · simp only [differences, Finset.mem_filter, controlled, update_self, ht]; simp
  have hr := (Gate.c (Ne.symm hj)).ray (plus (controlled i j x) (controlled i j y))
  rw [map_add, c_ket (Ne.symm hj), c_ket (Ne.symm hj),
    ctrl_twice (Ne.symm hj) x, ctrl_twice (Ne.symm hj) y] at hr
  exact hr
termination_by (differences x y).card
decreasing_by exact Finset.card_lt_card hlt

theorem two_point (i : Fin n) (hi : x i ≠ y i) (hc : Fourth c) :
    Ray n (ket x + c • ket y) := by
  have hp (a : ℂ) (ha : Ray n (ket x + a • ket y)) :
      Ray n (ket x + (I*a) • ket y) := by
    cases hx : x i
    · have hy : y i = true := by cases hy : y i <;> simp_all
      have ht := (Gate.s i).ray ha
      simp only [map_add, map_smul, s_ket] at ht
      simpa [hx, hy, smul_smul, mul_comm a I] using ht
    · have hy : y i = false := by cases hy : y i <;> simp_all
      have ht := Ray.scale I ((Gate.s i).ray ((Gate.s i).ray ((Gate.s i).ray ha)))
      simp only [map_add, map_smul, s_ket] at ht
      simpa [hx, hy, smul_smul, smul_add, I_mul_I, ← mul_assoc] using ht
  have h₀ := plus x y
  have h₁ := hp 1 (by simpa using h₀)
  have h₂ := hp _ h₁
  have h₃ := hp _ h₂
  rcases hc with rfl | rfl | rfl | rfl
  · simpa using h₀
  · simpa [I_mul_I] using h₂
  · simpa using h₁
  · simpa [I_mul_I] using h₃

end RankTransfer.Qubits.Clifford
