module

public import RankTransfer.Slicing

/-!
The two operations used in the face circuit. The first wire is the target
of the parity CNOT and is then measured. The rotation is H S†, or X H S†
(which equals H S). The other wires need not be separable.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits.Parity
open Pauli Complex
variable {n : ℕ}

def pair (b : Bool) (u v : Ket Bool) : Ket Bool :=
  WithLp.toLp 2 fun a => u (a ^^ b) * v a

def parity (n : ℕ) : StabilizerInstrument (n+2) (fun _ : Bool => n+1) where
  K b := {
    toFun v := WithLp.toLp 2 fun w => v (Fin.cons (w 0 ^^ b) w)
    map_add' _ _ := by apply PiLp.ext; intro; rfl
    map_smul' _ _ := by apply PiLp.ext; intro; rfl }
  complete v := by
    rw [← split_sq v]
    simp_rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun b w => ‖takeHead _ b v w‖ ^ 2)]
    refine Finset.sum_congr rfl fun w _ => ?_
    let e : Bool ≃ Bool := ⟨fun b => w 0 ^^ b, fun b => w 0 ^^ b,
      by intro b; simp, by intro b; simp⟩
    exact e.sum_comp (fun b => ‖v (Fin.cons b w)‖ ^ 2)
  free b v h := by
    convert row_ray (Ray.cnot (Fin.succ_ne_zero (0 : Fin (n+1))) h) b using 1
    apply PiLp.ext
    intro w
    simp [row, cx, Fin.update_cons_zero]

theorem at_cons (u : Ket Bool) (v : Fin n → Ket Bool) (a : Bool) (w : Bits n) :
    tensor (Fin.cons u v) (Fin.cons a w) = u a * tensor v w := by
  unfold tensor
  rw [WithLp.ofLp_toLp, Fin.prod_univ_succ]
  simp

theorem parity_product (b : Bool) (u v : Ket Bool) (r : Fin n → Ket Bool) :
    (parity n).K b (tensor (Fin.cons u (Fin.cons v r))) =
      tensor (Fin.cons (pair b u v) r) := by
  apply PiLp.ext
  intro w
  rw [← Fin.cons_self_tail w]
  change tensor _ (Fin.cons ((Fin.cons (w 0) (Fin.tail w) : Bits (n+1)) 0 ^^ b)
    (Fin.cons (w 0) (Fin.tail w))) = _
  rw [Fin.cons_zero, at_cons, at_cons, at_cons]
  simp [pair, mul_assoc]

def phaseFactor (x : Bool) : ℂ := if x then I else -I

def turn (x : Bool) (u : Ket Bool) : Ket Bool :=
  WithLp.toLp 2 fun a => (u false + signBit true a * (phaseFactor x * u true)) /
    (↑(Real.sqrt 2) : ℂ)

def rotate (x : Bool) (n : ℕ) : Q (n+1) →ₗ[ℂ] Q (n+1) where
  toFun v := WithLp.toLp 2 fun w =>
    (v (Fin.cons false (Fin.tail w)) +
      signBit true (w 0) * (phaseFactor x * v (Fin.cons true (Fin.tail w)))) /
        (↑(Real.sqrt 2) : ℂ)
  map_add' _ _ := by apply PiLp.ext; intro; simp; ring
  map_smul' _ _ := by apply PiLp.ext; intro; simp; ring

theorem rotate_product (x : Bool) (u : Ket Bool) (r : Fin n → Ket Bool) :
    rotate x n (tensor (Fin.cons u r)) = tensor (Fin.cons (turn x u) r) := by
  apply PiLp.ext
  intro w
  rw [← Fin.cons_self_tail w, at_cons]
  simp only [rotate, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Fin.tail_cons,
    Fin.cons_zero, at_cons, turn]
  ring

theorem rotate_free (x : Bool) {v : Q (n+1)} (h : Ray (n+1) v) :
    Ray (n+1) (rotate x n v) := by
  cases x
  · convert Ray.had 0 (Ray.s 0 (Ray.s 0 (Ray.s 0 h))) using 1
    apply PiLp.ext
    intro w
    rw [← Fin.cons_self_tail w]
    simp [-Fin.cons_self_tail, rotate, H, phase, Fin.update_cons_zero, phaseFactor, ← mul_assoc, I_mul_I]
  · convert Ray.had 0 (Ray.s 0 h) using 1
    apply PiLp.ext
    intro w
    rw [← Fin.cons_self_tail w]
    simp [-Fin.cons_self_tail, rotate, H, phase, Fin.update_cons_zero, phaseFactor]

theorem rotate_sq (x : Bool) (v : Q (n+1)) :
    ‖rotate x n v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [← split_sq, ← split_sq v]
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun b w => ‖takeHead _ b v w‖ ^ 2)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hf : ‖phaseFactor x‖ = 1 := by cases x <;> simp [phaseFactor]
  have h := parallelogram_law_with_norm ℂ (v (Fin.cons false w))
    (phaseFactor x * v (Fin.cons true w))
  rw [norm_mul, hf, one_mul] at h
  simp [takeHead, row, rotate, signBit, div_pow,
    Real.sq_sqrt, sub_eq_add_neg] at h ⊢
  linarith

/-- Input stacks are written in order of consumption. -/
def load (f : Ket Bool) (v : Fin n → Ket Bool) :
    (k : ℕ) → Fin (n+k) → Ket Bool
  | 0 => v
  | k+1 => Fin.cons f (load f v k)

theorem load_const (f : Ket Bool) (n k : ℕ) :
    load f (fun _ : Fin n => f) k = fun _ => f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [load, ih]

private def extend {m : ℕ} (e : Fin n ≃ Fin m) : Fin (n+1) ≃ Fin (m+1) :=
  ((finSuccEquiv _).trans (Equiv.optionCongr e)).trans (finSuccEquiv _).symm

private theorem extend_cons {m : ℕ} (e : Fin n ≃ Fin m) (u : Ket Bool) (v : Fin n → Ket Bool) :
    (Fin.cons u v : Fin (n+1) → Ket Bool) ∘ (extend e).symm = Fin.cons u (v ∘ e.symm) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [extend]
    rw [show e.optionCongr.symm none = none from rfl]
    rw [finSuccEquiv_symm_none, Fin.cons_zero]
  · simp [extend]
    rw [show e.optionCongr.symm (some j) = some (e.symm j) from rfl]
    rw [finSuccEquiv_symm_some, Fin.cons_succ]

/-- Move the surviving qubit past k unused inputs, leaving it untouched
    while the next subtree or trial runs. -/
theorem move (n k : ℕ) :
    ∃ e : Fin (n+k+1) ≃ Fin (n+1+k), ∀ (u f : Ket Bool) (v : Fin n → Ket Bool),
      (Fin.cons u (load f v k) : Fin (n+k+1) → Ket Bool) ∘ e.symm =
        load f (Fin.cons u v) k := by
  induction k with
  | zero => exact ⟨Equiv.refl _, fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨e, he⟩ := ih
    let z := (0 : Fin (n+k+1))
    let s := Equiv.swap (0 : Fin (n+k+2)) z.succ
    let t := extend e
    refine ⟨s.trans t, fun u f v => ?_⟩
    have swap : (Fin.cons u (Fin.cons f (load f v k)) : Fin (n+k+2) → Ket Bool) ∘ s.symm =
        Fin.cons f (Fin.cons u (load f v k)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [s, z]
      refine Fin.cases ?_ (fun a => ?_) j
      · simp [s, z]
      have h : a.succ.succ ≠ (1 : Fin (n+k+2)) := Fin.succ_injective _ |>.ne (Fin.succ_ne_zero a)
      simp [s, z, Equiv.swap_apply_def, h]
    change ((Fin.cons u (Fin.cons f (load f v k)) ∘ s.symm) ∘ t.symm) =
      Fin.cons f (load f (Fin.cons u v) k)
    rw [swap, ← he]
    exact extend_cons e _ _

theorem load_add (n k l : ℕ) :
    ∃ e : Fin (n+(k+l)) ≃ Fin (n+k+l), ∀ (f : Ket Bool) (v : Fin n → Ket Bool),
      load f v (k+l) ∘ e.symm = load f (load f v k) l := by
  induction l with
  | zero => exact ⟨Equiv.refl _, fun _ _ => rfl⟩
  | succ l ih =>
    obtain ⟨e, he⟩ := ih
    let t := extend e
    refine ⟨t, fun f v => ?_⟩
    change (Fin.cons f (load f v (k+l)) ∘ t.symm) = Fin.cons f (load f (load f v k) l)
    rw [← he]
    exact extend_cons e _ _

end RankTransfer.Qubits.Parity
