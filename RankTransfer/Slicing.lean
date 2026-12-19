module

public import RankTransfer.LinkedRows
public import RankTransfer.Selection

/-!
Computational measurements preserve the concrete Clifford-generated
cone, including outcomes of probability zero. Wires may be selected
in arbitrary order before grouping them back into blocks.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits
open Pauli Clifford Function Complex
variable {n : ℕ}

private theorem basis_rows (x : Bits (n+1)) :
    Linked (row (ket x) false) (row (ket x) true) := by
  rw [← Fin.cons_self_tail x]
  have e (a b : Bool) (z : Bits n) :
      row (ket (Fin.cons a z)) b = if b = a then ket z else 0 := by
    apply PiLp.ext
    intro w
    change ket (Fin.cons a z) (Fin.cons b w) = _
    by_cases h : b = a <;> simp only [ket_apply, Fin.cons_inj, h, ite_true, ite_false,
      true_and, false_and, PiLp.zero_apply]
  rw [e, e]
  cases x 0
  · exact .left (.basis _)
  · exact .right (.basis _)

private theorem cnot_rows {v : Q (n+1)} (h : Linked (row v false) (row v true))
    {i j : Fin (n+1)} (hne : i ≠ j) :
    Linked (row (cx i j v) false) (row (cx i j v) true) := by
  refine Fin.cases ?_ (fun p => ?_) i hne
  · refine Fin.cases ?_ (fun q _ => ?_) j
    · exact fun h => False.elim (h rfl)
    convert h.second (Orbit.x q .refl) using 1 <;>
      apply PiLp.ext <;> intro w <;> simp [row, cx, X, toggleAt, ← Fin.cons_update]
  · refine Fin.cases ?_ (fun q hn => ?_) j
    · intro _
      convert h.exchange p using 1 <;> apply PiLp.ext <;> intro w <;>
        cases e : w p <;> simp [row, cx, e, Fin.update_cons_zero]
    have hpq : p ≠ q := fun e => hn (congrArg Fin.succ e)
    convert h.map (.c hpq) using 1 <;> apply PiLp.ext <;> intro w <;>
      simp [row, ctrl, cx, ← Fin.cons_update]

theorem linked_rows {v : Q (n+1)} (h : Ray (n+1) v) :
    Linked (row v false) (row v true) := by
  induction h with
  | basis x => exact basis_rows x
  | scale c _ ih => exact ih.scale c
  | @had v i _ ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · convert ih.mix.scale (↑(Real.sqrt 2) : ℂ)⁻¹ using 1 <;>
        apply PiLp.ext <;> intro w <;>
        simp [H, row, Fin.update_cons_zero, signBit, div_eq_mul_inv, mul_comm, sub_eq_add_neg, mul_add]
    · convert ih.map (.h j) using 1 <;> apply PiLp.ext <;> intro w <;>
        simp [row, had, H, ← Fin.cons_update]
  | @s v i _ ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · convert ih.second (Orbit.phaseI .refl) using 1 <;> apply PiLp.ext <;> intro w <;>
        simp [row, phase]
    · exact ih.map (.s j)
  | cnot hij _ ih => exact cnot_rows ih hij
  | @mask v x _ ih =>
    have he (b : Bool) : row (zmask x v) b =
        signBit (x 0) b • mask (Fin.tail x) (row v b) := by
      apply PiLp.ext
      intro w
      simp [row, zmask, mask, Fin.prod_univ_succ, Fin.tail_def, mul_assoc]
    rw [he, he]
    have hm := ih.map (.m (Fin.tail x))
    cases h : x 0
    · simpa only [signBit, Bool.false_and, Bool.false_eq_true, ite_false, one_smul] using hm
    · simp only [signBit, Bool.true_and, Bool.false_eq_true, ite_false, ite_true,
        one_smul, neg_smul]
      exact hm.second (Orbit.neg .refl)

theorem row_ray {v : Q (n+1)} (h : Ray (n+1) v) (b : Bool) : Ray n (row v b) := by
  cases b
  · exact (linked_rows h).rays.1
  · exact (linked_rows h).rays.2

theorem last_ray {v : Q (n+1)} (h : Ray (n+1) v) (b : Bool) :
    Ray n (WithLp.toLp 2 fun w => v (Fin.snoc w b)) := by
  let e := (finSuccEquiv' (Fin.last n)).trans (finSuccEquiv n).symm
  convert row_ray (h.wires e) b using 1
  apply PiLp.ext
  intro w
  change v (Fin.snoc w b) = v (Fin.cons b w ∘ e)
  apply congrArg v.ofLp
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [e]
  · rw [Fin.snoc_castSucc, Function.comp_apply]
    have he : e j.castSucc = j.succ := by
      change (finSuccEquiv n).symm (finSuccEquiv' (Fin.last n) j.castSucc) = _
      rw [← Fin.succAbove_last_apply, finSuccEquiv'_succAbove, finSuccEquiv_symm_some]
    rw [he, Fin.cons_succ]

theorem slice_ray : SliceClosed Ray := by
  intro m l
  induction l with
  | zero =>
    intro z v h
    convert h using 1
    apply PiLp.ext
    intro a
    change v (Fin.append a z) = v a
    apply congrArg v.ofLp
    funext i
    exact Fin.append_left a z i
  | succ l ih =>
    intro z v h
    convert ih (Fin.init z) _ (last_ray h (z (Fin.last l))) using 1
    apply PiLp.ext
    intro a
    change v (Fin.append a z) = v (Fin.snoc (Fin.append a (Fin.init z)) (z (Fin.last l)))
    rw [← Fin.append_snoc, Fin.snoc_init_self]

open Products

theorem restriction_blocks (d : ℕ) : RestrictionClosed (blocks d) := by
  rintro m k l e z _ ⟨v,hv,rfl⟩
  let p : Fin (m*d) ≃ Fin (k*d + l*d) :=
    finProdFinEquiv.symm.trans ((e.symm.prodCongr (Equiv.refl (Fin d))).trans
      ((Equiv.sumProdDistrib _ _ _).trans
        ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)))
  refine ⟨_, slice_ray (k*d) (l*d) (regroup l d Bool z) _ (hv.wires p), ?_⟩
  apply PiLp.ext
  intro w
  change v (Fin.append (regroup k d Bool w) (regroup l d Bool z) ∘ p) =
    v (regroup m d Bool (joinIndex e (Bits d) (w,z)))
  apply congrArg v.ofLp
  funext i
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨a,rfl⟩ := e.surjective a
  cases a <;> simp [p, regroup, joinIndex, Fin.append_left, Fin.append_right]

theorem slice_blocks (d : ℕ) : SliceClosed (blocks d) := by
  intro k l z v h
  convert restriction_blocks d finSumFinEquiv z v h using 1
  apply PiLp.ext
  intro w
  change v (Fin.append w z) = v (joinIndex finSumFinEquiv _ (w,z))
  apply congrArg v.ofLp
  funext i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j <;> simp [joinIndex, Fin.append_left, Fin.append_right]

end RankTransfer.Qubits
