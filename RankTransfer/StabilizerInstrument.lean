module

public import RankTransfer.Qubits

/-!
Finite instruments on qubit registers. Each branch may have a different
output width. Completeness always refers to the entire input space.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits
open Pauli
variable {m n : ℕ}

def wires (e : Fin n ≃ Fin m) : Q n →ₗ[ℂ] Q m :=
  permute (e.symm.arrowCongr (Equiv.refl Bool))

theorem wires_sq (e : Fin n ≃ Fin m) (v : Q n) :
    ‖wires e v‖ ^ 2 = ‖v‖ ^ 2 := permute_sq _ _

theorem wires_tensor (e : Fin n ≃ Fin m) (u : Fin n → Ket Bool) :
    wires e (tensor u) = tensor (u ∘ e.symm) := by
  apply PiLp.ext
  intro a
  change (∏ i, u i (a (e i))) = ∏ j, u (e.symm j) (a j)
  rw [← Equiv.prod_comp e (fun j => u (e.symm j) (a j))]
  simp

theorem Ray.wires {v : Q n} (h : Ray n v) (e : Fin n ≃ Fin m) :
    Ray m (Qubits.wires e v) := by
  induction h with
  | basis a =>
    let f := e.symm.arrowCongr (Equiv.refl Bool)
    convert Ray.basis (f.symm a) using 1
    apply PiLp.ext
    intro w
    change EuclideanSpace.basisFun _ ℂ a (f w) = EuclideanSpace.basisFun _ ℂ (f.symm a) w
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply,
      Equiv.eq_symm_apply]
  | scale c _ ih =>
    rw [map_smul]
    exact .scale c ih
  | @had v i _ ih =>
    convert Ray.had (e i) ih using 1
    apply PiLp.ext
    intro w
    simp [Qubits.wires, permute, H]
    change v (Function.update (w ∘ e) i false) + signBit true (w (e i)) *
      v (Function.update (w ∘ e) i true) = v (Function.update w (e i) false ∘ e) +
      signBit true (w (e i)) * v (Function.update w (e i) true ∘ e)
    rw [Function.update_comp_eq_of_injective w e.injective,
      Function.update_comp_eq_of_injective w e.injective]
  | @s v i _ ih =>
    convert Ray.s (e i) ih using 1
    apply PiLp.ext
    intro w
    rfl
  | @cnot v i j h _ ih =>
    convert Ray.cnot (e.injective.ne h) ih using 1
    apply PiLp.ext
    intro w
    exact congrArg (fun z => v z)
      (Function.update_comp_eq_of_injective w e.injective j (w (e i) ^^ w (e j))).symm
  | @mask v a _ ih =>
    convert Ray.mask (a ∘ e.symm) ih using 1
    apply PiLp.ext
    intro w
    change (∏ i, signBit (a i) (w (e i))) * v (w ∘ e) =
      (∏ j, signBit (a (e.symm j)) (w j)) * v (w ∘ e)
    rw [← Equiv.prod_comp e (fun j => signBit (a (e.symm j)) (w j))]
    simp

/-- Remove the singleton wire index of each block. -/
def singles (n : ℕ) : Bits n ≃ Words n (Bits 1) where
  toFun w i _ := w i
  invFun w i := w i 0
  left_inv _ := rfl
  right_inv w := by funext i j; rw [Subsingleton.elim j 0]

theorem blocks_one {v : Ket (Words n (Bits 1))} :
    blocks 1 n v ↔ Ray n (permute (singles n) v) := by
  let e : Fin (n*1) ≃ Fin n := finCongr (Nat.mul_one n)
  have eq (a : Bits n) : regroup n 1 Bool (singles n a) = a ∘ e := by
    funext i
    change a i.divNat = a (e i)
    congr 1
    apply Fin.ext
    simp [Fin.divNat, e]
  constructor
  · rintro ⟨s, hs, rfl⟩
    convert hs.wires e using 1
    apply PiLp.ext
    intro a
    exact congrArg (fun w => s w) (eq a)
  · intro h
    refine ⟨_, h.wires e.symm, ?_⟩
    apply PiLp.ext
    intro w
    obtain ⟨a, rfl⟩ := (singles n).surjective w
    change v (singles n (regroup n 1 Bool (singles n a) ∘ e.symm)) = v (singles n a)
    rw [eq]
    simp [Function.comp_assoc]

def takeHead (n : ℕ) (b : Bool) : Q (n+1) →ₗ[ℂ] Q n where
  toFun v := row v b
  map_add' _ _ := by apply PiLp.ext; intro; rfl
  map_smul' _ _ := by apply PiLp.ext; intro; rfl

theorem split_sq (v : Q (n+1)) :
    (∑ b, ‖takeHead n b v‖ ^ 2) = ‖v‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [← Fintype.sum_prod_type']
  exact (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp (fun a => ‖v a‖ ^ 2)

structure StabilizerInstrument (n : ℕ) {Y : Type} [Fintype Y] (width : Y → ℕ) where
  K : (y : Y) → Q n →ₗ[ℂ] Q (width y)
  complete : ∀ v, ∑ y, ‖K y v‖ ^ 2 = ‖v‖ ^ 2
  free : ∀ y v, Ray n v → Ray (width y) (K y v)

namespace StabilizerInstrument
variable {Y Z : Type} [Fintype Y] [Fintype Z] {b : Y → ℕ}

def seq (A : StabilizerInstrument n b) {c : Y → Z → ℕ}
    (B : ∀ y, StabilizerInstrument (b y) (c y)) :
    StabilizerInstrument n (fun p : Y × Z => c p.1 p.2) where
  K p := ((B p.1).K p.2).comp (A.K p.1)
  complete v := by
    rw [Fintype.sum_prod_type]
    rw [← A.complete v]
    exact Finset.sum_congr rfl fun y _ => (B y).complete (A.K y v)
  free y v h := (B y.1).free _ _ (A.free _ _ h)

end StabilizerInstrument
end RankTransfer.Qubits
