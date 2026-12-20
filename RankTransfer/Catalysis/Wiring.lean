module

public import RankTransfer.Catalysis.Action
public import RankTransfer.Distill.Spectator

/-!
Wire permutations for one use of the catalyst. The first two T
outputs are set aside and the third is passed to the next stage.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace RankTransfer.Qubits.Catalysis
open Pauli Distill Complex Concentration

open Concentrate (Triple)

abbrev Source (j : ℕ) := Bool × Words j Triple
variable (j l : ℕ)

def headCCZ : Source (j+1) ≃ Four × Words j Triple where
  toFun s := ((s.1, s.2 0), Fin.tail s.2)
  invFun s := (s.1.1, Fin.cons s.1.2 s.2)
  left_inv s := by simp
  right_inv s := by simp

def recycle : Triple × Words j Triple ≃ Source j × Bits 2 where
  toFun s := ((s.1 2, s.2), ![s.1 0, s.1 1])
  invFun s := (![s.2 0,s.2 1,s.1.1], s.1.2)
  left_inv s := Prod.ext (Code.triple s.1) rfl
  right_inv s := Prod.ext rfl (by
    funext i; exact Fin.cases rfl (fun i => Fin.cases rfl (fun t => Fin.elim0 t) i) i)

def twoWires : Bits (l+2) ≃ Bits l × Bits 2 where
  toFun s := (Fin.tail (Fin.tail s), ![s 0, s 1])
  invFun s := Fin.cons (s.2 0) (Fin.cons (s.2 1) s.1)
  left_inv s := by
    change Fin.cons (s 0) (Fin.cons ((Fin.tail s) 0) (Fin.tail (Fin.tail s))) = s
    rw [Fin.cons_self_tail, Fin.cons_self_tail]
  right_inv s := Prod.ext (by simp) (by
    funext i; exact Fin.cases rfl (fun i => Fin.cases rfl (fun t => Fin.elim0 t) i) i)

theorem wired_pair {n} {x y : Bits n → Bool} (hx : Wire n x) (hy : Wire n y) :
    wired (fun w => (![x w,y w] : Bits 2)) := by
  intro i
  exact Fin.cases hx (fun i => Fin.cases hy (fun j => Fin.elim0 j) i) i

theorem wired_head {n} {a : Bits n → Source (j+1)} (h : wired a) :
    wired (fun w => headCCZ j (a w)) := ⟨⟨h.1,h.2 0⟩,fun i => h.2 i.succ⟩

theorem wired_recycle {n} {a : Bits n → Triple × Words j Triple} (h : wired a) :
    wired (fun w => recycle j (a w)) :=
  ⟨⟨h.1 2,h.2⟩,wired_pair (h.1 0) (h.1 1)⟩

theorem wired_two {n} {a : Bits n → Bits (l+2)} (h : wired a) :
    wired (fun w => twoWires l (a w)) :=
  ⟨fun i => h i.succ.succ,wired_pair (h 0) (h 1)⟩

def start (j : ℕ) := joint (copies j ccz)

theorem split_start (s : Source (j+1)) :
    start (j+1) s = pairKet (joint ccz) (copies j ccz) (headCCZ j s) := by
  simp [headCCZ, start, pairKet, joint, copies, tensor, Fin.prod_univ_succ, Fin.tail, mul_assoc]

theorem split_recycle (s : Triple × Words j Triple) :
    pairKet (copies 3 magic) (copies j ccz) s =
      pairKet (start j) (copies 2 magic) (recycle j s) := by
  simp [recycle, start, pairKet, joint, copies, tensor, Fin.prod_univ_succ]
  ring

theorem split_two (s : Bits (l+2)) :
    copies (l+2) magic s = pairKet (copies l magic) (copies 2 magic) (twoWires l s) := by
  simp [twoWires, pairKet, copies, tensor, Fin.prod_univ_succ, Fin.tail]
  ring

end RankTransfer.Qubits.Catalysis
