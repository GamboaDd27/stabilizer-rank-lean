module

public import RankTransfer.ParityGates

/-!
A binary parity tree retains a qubit on every transcript until the final
accept/reject decision. A node consumes disjoint copies for its two children.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits.Parity
open Pauli
variable {f u v : Ket Bool} {k l : ℕ}

structure Tree (f : Ket Bool) (k : ℕ) (u : Ket Bool) where
  Y : Type
  fin : Fintype Y
  even : Y
  amp : Y → Ket Bool
  hit : amp even = u
  run : ∀ n, letI := fin
             StabilizerInstrument (n+k) (fun _ : Y => n+1)
  track : ∀ n y (r : Fin n → Ket Bool),
    (run n).K y (tensor (load f r k)) = tensor (Fin.cons (amp y) r)

attribute [instance] Tree.fin

def leaf (f : Ket Bool) : Tree f 1 f where
  Y := Unit
  fin := inferInstance
  even := ()
  amp _ := f
  hit := rfl
  run n := {
    K _ := LinearMap.id
    complete v := by rw [Fintype.sum_unique]; rfl
    free _ _ h := h }
  track _ _ _ := rfl

def Tree.rot (A : Tree f k u) (x : Bool) : Tree f k (turn x u) where
  Y := A.Y
  fin := A.fin
  even := A.even
  amp y := turn x (A.amp y)
  hit := by rw [A.hit]
  run n := {
    K y := (rotate x n).comp ((A.run n).K y)
    complete v := by simp only [LinearMap.comp_apply, rotate_sq, (A.run n).complete]
    free y _ h := rotate_free _ ((A.run n).free y _ h) }
  track n y r := by
    change rotate x n ((A.run n).K y (tensor (load f r k))) = _
    rw [A.track, rotate_product]

def Tree.node (A : Tree f k u) (B : Tree f l v) :
    Tree f (k+l) (pair false u v) := by
  let first (n : ℕ) : StabilizerInstrument (n+(k+l)) (fun _ : B.Y => n+1+k) :=
    { K := fun y => (wires (move n k).choose).comp
        (((B.run (n+k)).K y).comp (wires (load_add n k l).choose))
      complete := fun w => by
        simp only [LinearMap.comp_apply, wires_sq, (B.run (n+k)).complete]
      free := fun y w h =>
        ((B.run (n+k)).free y _ (h.wires _)).wires _ }
  let both (n : ℕ) : StabilizerInstrument (n+(k+l)) (fun _ : B.Y × A.Y => n+2) :=
    (first n).seq (c := fun _ _ => n+2) (fun _ => A.run (n+1))
  refine {
    Y := (B.Y × A.Y) × Bool
    fin := inferInstance
    even := ((B.even, A.even), false)
    amp := fun p => pair p.2 (A.amp p.1.2) (B.amp p.1.1)
    hit := by rw [A.hit, B.hit]
    run := fun n => (both n).seq (c := fun _ _ => n+1) (fun _ => parity n)
    track := ?_ }
  rintro n ⟨⟨b,a⟩,bit⟩ r
  change (parity n).K bit ((A.run (n+1)).K a (wires (move n k).choose
    ((B.run (n+k)).K b (wires (load_add n k l).choose (tensor (load f r (k+l))))))) = _
  rw [wires_tensor, (load_add n k l).choose_spec, B.track, wires_tensor,
    (move n k).choose_spec, A.track, parity_product]

def accepted (f : Ket Bool) : Ket Bool :=
  let a := pair false f f
  pair false (turn true (pair false a a))
    (turn false (pair false (turn false a) (turn false a)))

/-- Four pairs, two checks within the halves, and a final cross check. -/
def eight (f : Ket Bool) : Tree f 8 (accepted f) :=
  let A := (leaf f).node (leaf f)
  let L := (A.node A).rot true
  let J := ((A.rot false).node (A.rot false)).rot false
  L.node J

end RankTransfer.Qubits.Parity
