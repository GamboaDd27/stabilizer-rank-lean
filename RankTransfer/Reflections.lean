module

public import RankTransfer.Qubits
public import RankTransfer.Averaging

/-! The single-qubit Clifford (X + Y)/√2, in T coordinates, is a sign.
The implemented map below is SX, with a compensating scalar on the ray. -/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits
open Pauli
open scoped InnerProductSpace
variable {k : ℕ}

def reflect (a : Bits k) : Q k →ₗ[ℂ] Q k where
  toFun := zmask a
  map_add' v w := by
    apply PiLp.ext
    intro b
    exact mul_add _ _ _
  map_smul' c v := by
    apply PiLp.ext
    intro b
    exact mul_left_comm _ c _

def origin (k : ℕ) : Q k := EuclideanSpace.basisFun _ ℂ (zeroWord k)

theorem origin_norm (k : ℕ) : ‖origin k‖ = 1 := (EuclideanSpace.basisFun (Bits k) ℂ).norm_eq_one _

theorem decode_origin (k : ℕ) : decode k (origin k) = copies k magic := by
  apply PiLp.ext
  intro w
  simp [decode, origin, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
    PiLp.single_apply, cols, parallel, copies, tensor, magic, zeroWord]

theorem reflect_iso (a : Bits k) (w : Q k) : ‖reflect a w‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h (x y : Bool) : ‖signBit x y‖ = 1 := by cases x <;> cases y <;> simp [signBit]
  change ‖(∏ i, signBit (a i) (b i)) * w b‖ ^ 2 = _
  simp [norm_prod, h]

theorem reflect_fixes (a : Bits k) (w : Q k) :
    ⟪origin k, reflect a w⟫_ℂ = ⟪origin k, w⟫_ℂ := by
  rw [origin, basis_coeff, basis_coeff]
  change (∏ i, signBit (a i) false) * _ = _
  simp [signBit]

theorem reflect_center (w : Q k) (h : ⟪origin k, w⟫_ℂ = 1) :
    ∑ a : Bits k, (reflect a w - origin k) = 0 := by
  rw [origin, basis_coeff] at h
  apply PiLp.ext
  intro b
  rw [← basis_coeff b, inner_sum]
  simp_rw [basis_coeff]
  by_cases hb : b = zeroWord k
  · subst b
    apply Finset.sum_eq_zero
    intro a _
    change (∏ i, signBit (a i) false) * w (zeroWord k) - origin k (zeroWord k) = 0
    simp [h, signBit, origin, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  · have hex : ∃ i, b i = true := by
      by_contra! hc
      apply hb
      funext i
      change b i = false
      cases hh : b i
      · rfl
      · exact False.elim (hc i hh)
    obtain ⟨j, hj⟩ := hex
    have hh : (∑ a : Bits k, ∏ i, signBit (a i) (b i)) = 0 := by
      rw [← Fintype.prod_sum (fun i x => signBit x (b i))]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [signBit, hj])
    have he : origin k b = 0 := by
      simp [origin, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
        hb]
    change (∑ a : Bits k, ((∏ i, signBit (a i) (b i)) * w b - origin k b)) = 0
    simp [he, ← Finset.sum_mul, hh]

private def flip (i : Fin k) (v : Q k) : Q k :=
  WithLp.toLp 2 fun w => v (Function.update w i (!(w i)))

private theorem flip_free (i : Fin k) {v : Q k} (hv : Ray k v) : Ray k (flip i v) := by
  have h : H i (phase i (phase i (H i v))) = flip i v := by
    have hs : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
    have hn : (↑(Real.sqrt 2) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
    apply PiLp.ext
    intro w
    cases h : w i <;> simp [flip, H, phase, h, signBit, Function.update_idem,
      ← mul_assoc, Complex.I_mul_I] <;> field_simp <;> rw [hs] <;> ring
  rw [← h]
  exact Ray.had i (Ray.s i (Ray.s i (Ray.had i hv)))

private def oneSign (i : Fin k) (v : Q k) : Q k :=
  WithLp.toLp 2 fun b => signBit true (b i) * v b

private def omegaT := ((↑(Real.sqrt 2) : ℂ) / 2) * (1 + Complex.I)

private theorem table (b a : Bool) :
    (if b then Complex.I else 1) * tmat () (!b) a =
    omegaT * (tmat () b a * signBit true a) := by
  have hs : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  cases b <;> cases a <;> simp [omegaT, tmat, signBit] <;> ring_nf <;>
    simp [hs, Complex.I_sq] <;> ring

private theorem decode_oneSign (i : Fin k) (w : Q k) :
    phase i (flip i (decode k w)) = omegaT • decode k (oneSign i w) := by
  apply PiLp.ext
  intro b
  let d := Function.update b i (!(b i))
  change (if b i then Complex.I else 1) * (∑ a, (∏ j, tmat () (d j) (a j)) * w a) =
    omegaT * ∑ a, (∏ j, tmat () (b j) (a j)) * (signBit true (a i) * w a)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_prod_erase _ (fun j => tmat () (d j) (a j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => tmat () (b j) (a j)) (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i, tmat () (d j) (a j)) =
      ∏ j ∈ Finset.univ.erase i, tmat () (b j) (a j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [d, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he, show d i = !(b i) by simp [d], ← mul_assoc, ← mul_assoc, table]
  ring

private theorem oneSign_free (i : Fin k) {w : Q k} (hw : tRays k w) :
    tRays k (oneSign i w) := by
  have hn : omegaT ≠ 0 := by
    unfold omegaT
    refine mul_ne_zero (by simp) ?_
    intro h
    have h' := congrArg Complex.re h
    norm_num at h'
  have h := Ray.s i (flip_free i (show Ray k (decode k w) from hw))
  rw [decode_oneSign] at h
  have h' := Ray.scale omegaT⁻¹ h
  rw [inv_smul_smul₀ hn] at h'
  exact h'

theorem reflect_free (a : Bits k) (w : Q k) (hw : tRays k w) :
    tRays k (reflect a w) := by
  let f (s : Finset (Fin k)) : Q k :=
    WithLp.toLp 2 fun b => (∏ i ∈ s, signBit (a i) (b i)) * w b
  suffices h : ∀ s, tRays k (f s) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have he : f ∅ = w := by apply PiLp.ext; intro; simp [f]
    rwa [he]
  | @insert i s hi ih =>
    cases h : a i
    · have he : f (insert i s) = f s := by
        apply PiLp.ext
        intro b
        simp [f, Finset.prod_insert hi, h, signBit]
      rwa [he]
    · have he : f (insert i s) = oneSign i (f s) := by
        apply PiLp.ext
        intro b
        simp [f, Finset.prod_insert hi, h, oneSign, mul_assoc]
      rw [he]
      exact oneSign_free i ih

def phaseOrbit (k : ℕ) : Averaging.Orbit (tRays k) (origin k) (Bits k) :=
  ⟨reflect, reflect_free, reflect_iso, reflect_center, reflect_fixes⟩

def halfRank (k : ℕ) := chi (Ray k) (1/2) (copies k magic)

/-- The rank at error 1/2 bounds every T-basis coordinate, with a constant loss. -/
theorem overlap_from_half {r : ℕ} (v : Q k) (hv : RankLE (tRays k) r v) :
    ‖v (zeroWord k)‖ ^ 2 * halfRank k ≤ 5 * (r : ℝ) * ‖v‖ ^ 2 := by
  have hs (s : ℕ) (h : Approx (tRays k) s (1/2) (origin k)) :
      (halfRank k : ℝ) ≤ (s : ℝ) := by
    obtain ⟨u, hu, he⟩ := h
    have ha : Approx (Ray k) s (1/2) (copies k magic) := by
      refine ⟨decode k u, hu.map _ (fun _ h => h), ?_⟩
      rw [← decode_origin, ← map_sub]
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mp
        ((decode_sq _).trans_le ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr he))
    exact_mod_cast (Nat.sInf_le (s := {r | Approx (Ray k) r (1/2) (copies k magic)}) ha :
      halfRank k ≤ s)
  have h := Averaging.half_to_overlap (phaseOrbit k) (origin_norm k) hs hv
  rw [origin, basis_coeff] at h
  exact h

end RankTransfer.Qubits
