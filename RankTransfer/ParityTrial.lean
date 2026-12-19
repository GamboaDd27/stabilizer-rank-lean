module

public import RankTransfer.ParityTree

/-!
Heralded single-output trials. Rejecting a transcript measures the remaining
qubit as well. All branches keep their unnormalized complex coefficients.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits.Parity
open Pauli
variable {m n k : ℕ} {f u : Ket Bool}

def bit (b : Bool) : ℕ := if b then 1 else 0

/-- m outputs already kept, n inputs reserved for later trials. -/
def stack (f u : Ket Bool) (m n : ℕ) := tensor (load f (fun _ : Fin m => u) n)

structure Trial (k : ℕ) (f u : Ket Bool) (s : ℝ) where
  outcomes : ℕ
  ok : Fin outcomes → Bool
  coeff : Fin outcomes → ℂ
  hit : (∑ y, if ok y then ‖coeff y‖ ^ 2 else 0) = s
  run : ∀ m n, StabilizerInstrument (m+n+k)
    (fun y : Fin outcomes => m + bit (ok y) + n)
  track : ∀ m n y, (run m n).K y (tensor (load f (load f (fun _ : Fin m => u) n) k)) =
    coeff y • stack f u (m + bit (ok y)) n

theorem tensor_scale (c : ℂ) (u : Ket Bool) (r : Fin m → Ket Bool) :
    tensor (Fin.cons (c • u) r) = c • tensor (Fin.cons u r) := by
  apply PiLp.ext
  intro w
  rw [← Fin.cons_self_tail w, PiLp.smul_apply, at_cons, at_cons, PiLp.smul_apply]
  exact mul_assoc _ _ _

theorem head_product (b : Bool) (u : Ket Bool) (r : Fin m → Ket Bool) :
    takeHead m b (tensor (Fin.cons u r)) = u b • tensor r := by
  apply PiLp.ext
  intro w
  exact at_cons u r b w

private theorem split_sum {Y : Type} [Fintype Y] [DecidableEq Y] (a : Y) (g : Y → ℝ) :
    g a + (∑ y : {y // y ≠ a}, g y) = ∑ y, g y := by
  rw [← Finset.sum_subtype (Finset.univ.erase a) (p := fun y => y ≠ a)
    (by intro y; simp) g]
  exact Finset.add_sum_erase _ _ (Finset.mem_univ _)

/-- Keep the all-even amplitude c • u. Every other transcript records
    an extra output bit and leaves no quantum output from this attempt. -/
def herald (c : ℂ) (A : Tree f k (c • u)) : Trial k f u (‖c‖ ^ 2) := by
  classical
  let Bad := {y : A.Y // y ≠ A.even}
  let Y := Option (Bad × Bool)
  let g : Y → ℂ
    | none => c
    | some (y,b) => A.amp y b
  let D (m n : ℕ) : StabilizerInstrument (m+n+k)
      (fun y : Y => m + bit y.isNone + n) :=
    { K := fun y => match y with
        | none => (wires (move m n).choose).comp ((A.run (m+n)).K A.even)
        | some (a,b) => (takeHead (m+n) b).comp ((A.run (m+n)).K a)
      complete := fun v => by
        rw [Fintype.sum_option, Fintype.sum_prod_type]
        change ‖wires (move m n).choose ((A.run (m+n)).K A.even v)‖ ^ 2 +
          (∑ a : Bad, ∑ b, ‖takeHead (m+n) b ((A.run (m+n)).K a v)‖ ^ 2) = _
        simp_rw [wires_sq, split_sq]
        exact (split_sum A.even (fun y => ‖(A.run (m+n)).K y v‖ ^ 2)).trans
          ((A.run (m+n)).complete v)
      free := fun y v h => by
        rcases y with _ | ⟨a,b⟩
        · exact ((A.run (m+n)).free A.even v h).wires (move m n).choose
        · exact row_ray ((A.run (m+n)).free a v h) b }
  let e := (Fintype.equivFin Y).symm
  refine {
    outcomes := Fintype.card Y
    ok := fun i => (e i).isNone
    coeff := fun i => g (e i)
    hit := ?_
    run := fun m n => {
      K := fun i => (D m n).K (e i)
      complete := fun v => (e.sum_comp (fun y => ‖(D m n).K y v‖ ^ 2)).trans
        ((D m n).complete v)
      free := fun i => (D m n).free (e i) }
    track := ?_ }
  · rw [e.sum_comp (fun y => if y.isNone then ‖g y‖ ^ 2 else 0)]
    simp [g]
  · intro m n i
    let r := load f (fun _ : Fin m => u) n
    change (D m n).K (e i) (tensor (load f r k)) =
      g (e i) • stack f u (m + bit (e i).isNone) n
    generalize e i = y
    rcases y with _ | ⟨a,b⟩
    · change wires (move m n).choose ((A.run (m+n)).K A.even (tensor (load f r k))) =
        c • stack f u (m+1) n
      rw [A.track, A.hit, tensor_scale, map_smul, wires_tensor]
      unfold r
      rw [(move m n).choose_spec]
      have hu : (Fin.cons u (fun _ : Fin m => u) : Fin (m+1) → Ket Bool) = fun _ => u :=
        load_const u m 1
      rw [hu]
      rfl
    · change takeHead (m+n) b ((A.run (m+n)).K a (tensor (load f r k))) =
        A.amp a b • tensor r
      rw [A.track, head_product]

end RankTransfer.Qubits.Parity
