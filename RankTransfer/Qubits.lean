module

public import RankTransfer.Pauli
public import RankTransfer.Universal
/-!
Concrete qubit coordinates. The inductive ray predicate uses scaled computational
basis vectors and the generating Clifford gates H, S and CNOT. Pauli Z masks
are included explicitly. Their action on the T basis is proved below.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Real Complex
namespace RankTransfer.Qubits
open Pauli
variable {n k d : ℕ}

def signBit (a b : Bool) : ℂ := if a && b then -1 else 1
def zmask (a : Bits n) (v : Q n) : Q n :=
  WithLp.toLp 2 fun w => (∏ i, signBit (a i) (w i)) * v w
def H (i : Fin n) (v : Q n) : Q n := WithLp.toLp 2 fun w =>
  (v (Function.update w i false) + signBit true (w i) * v (Function.update w i true))
    / (↑(Real.sqrt 2) : ℂ)
def phase (i : Fin n) (v : Q n) : Q n :=
  WithLp.toLp 2 fun w => (if w i then I else 1) * v w
def cx (i j : Fin n) (v : Q n) : Q n :=
  WithLp.toLp 2 fun w => v (Function.update w j ((w i) ^^ (w j)))

inductive Ray (n : ℕ) : Q n → Prop where
  | basis (a : Bits n) : Ray n (EuclideanSpace.basisFun (Bits n) ℂ a)
  | scale {v : Q n} (c : ℂ) : Ray n v → Ray n (c • v)
  | had {v : Q n} (i : Fin n) : Ray n v → Ray n (H i v)
  | s {v : Q n} (i : Fin n) : Ray n v → Ray n (phase i v)
  | cnot {v : Q n} {i j : Fin n} : i ≠ j → Ray n v → Ray n (cx i j v)
  | mask {v : Q n} (a : Bits n) : Ray n v → Ray n (zmask a v)

def blocks (d : ℕ) : Family (Bits d) := fun m => grouped Ray m d

theorem blocks_basis (d : ℕ) : BasisClosed (blocks d) := by
  intro m a
  let e := regroup m d Bool
  refine ⟨_, Ray.basis (e a), ?_⟩
  apply PiLp.ext
  intro w
  change EuclideanSpace.basisFun _ ℂ (e a) (e w) = EuclideanSpace.basisFun _ ℂ a w
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply,
    e.injective.eq_iff]

/-- Column false is |T⟩, column true is Z|T⟩. -/
def tmat (_ : Unit) (b a : Bool) : ℂ :=
  if b then signBit a b * ((1 + I) / 2) else (↑(Real.sqrt 2) : ℂ) / 2

def magic : Ket Bool := WithLp.toLp 2 fun b => tmat () b false

theorem tmat_tp : IsTP tmat := by
  have hh : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  intro i j
  cases i <;> cases j <;>
    simp [gram, tmat, signBit, map_ofNat] <;>
    ring_nf <;> simp [Complex.I_sq, hh] <;> norm_num

def cols (k : ℕ) := parallel (fun _ : Fin k => tmat)
def decode (k : ℕ) := act (cols k (fun _ => ()))
def tRays : Family Bool := fun k v => Ray k (decode k v)

theorem decode_sq (v : Q k) : ‖decode k v‖ ^ 2 = ‖v‖ ^ 2 := by
  have h := (parallel_tp (fun _ : Fin k => tmat) (fun _ => tmat_tp)).complete v
  rw [Fintype.sum_unique] at h
  exact h

theorem decode_zero (v : Q k) : ⟪copies k magic, decode k v⟫_ℂ = v (zeroWord k) := by
  have h := parallel_tp (fun _ : Fin k => tmat) (fun _ => tmat_tp)
  have hc (a : Bits k) : (∑ w, conj (copies k magic w) * cols k (fun _ => ()) w a) =
      if zeroWord k = a then 1 else 0 := by
    have he := h (zeroWord k) a
    rw [gram, Fintype.sum_unique] at he
    exact he
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, decode, act_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ a, (∑ w, conj (copies k magic w) * cols k (fun _ => ()) w a) * v a := by
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    _ = _ := by simp [hc]

private theorem sign_xor (i j b : Bool) :
    tmat () b (i ^^ j) = signBit i b * tmat () b j := by
  cases i <;> cases j <;> cases b <;> simp [tmat, signBit]

theorem decode_toggle (a : Bits k) (v : Q k) :
    decode k (permute (toggle a) v) = zmask a (decode k v) := by
  apply PiLp.ext
  intro w
  change (∑ j, cols k (fun _ => ()) w j * v (toggle a j)) =
    (∏ i, signBit (a i) (w i)) * ∑ j, cols k (fun _ => ()) w j * v j
  rw [← Equiv.sum_comp (toggle a) (fun j => cols k (fun _ => ()) w j * v (toggle a j)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hh : toggle a (toggle a j) = j := (toggle a).left_inv j
  rw [hh]
  simp only [cols, parallel, toggle, Equiv.coe_fn_mk, sign_xor, Finset.prod_mul_distrib,
    mul_assoc]

theorem t_closed (k : ℕ) : ZClosed (tRays k) := by
  intro a v hv
  change Ray k (decode k (permute (toggle a) v))
  rw [decode_toggle]
  exact Ray.mask a hv

/-- Labib–Russo's T estimate in ordinary computational coordinates. -/
def TFidelity : Prop :=
  ∀ k : ℕ, 0 < k → ∀ (r : ℕ) (w : Q k), RankLE (Ray k) r w →
    ‖⟪copies k magic, w⟫_ℂ‖ ^ 2 * seedWeight k ≤ (r : ℝ) * ‖w‖ ^ 2

theorem seed_of_fidelity (Hseed : TFidelity) : SeedFamily tRays := by
  intro k hk r v hv
  have hh := Hseed k hk r _ (hv.map (decode k) (fun _ h => h))
  rw [decode_zero, decode_sq] at hh
  exact hh

end RankTransfer.Qubits

