module

public import RankTransfer.Distill.Measurement

/-!
Apply a complete trial while leaving a second register unchanged.
The tensor formula is needed only on the specified product input.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace RankTransfer.Qubits.Distill
open Pauli

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def pairKet (v : Ket A) (w : Ket B) : Ket (A × B) :=
  WithLp.toLp 2 fun a => v a.1 * w a.2

def EqualWires (C : Type) [Fintype C] [Ports C] [DecidableEq C] :=
  Free (fun a b : C => if a = b then 1 else 0)

theorem eq_bits (n : ℕ) : EqualWires (Bits n) :=
  fun {_} {_} {_} h k => bitEq h k

theorem eq_words [Ports C] [DecidableEq C] (h : EqualWires C) (n : ℕ) :
    EqualWires (Words n C) := by
  intro m a b ha hb
  have e (w : Bits m) : (if a w = b w then (1 : ℂ) else 0) =
      ∏ i, if a w i = b w i then 1 else 0 := by
    rw [Fintype.prod_boole]; simp [funext_iff]
  simp_rw [e]
  exact Factor.prod _ fun i => h (ha i) (hb i)

namespace Trial
variable [Ports A] [Ports B] [Ports C] [DecidableEq A] (T : Trial A B)

abbrev spectator [DecidableEq C] (h : EqualWires C) : Trial (A × C) (B × C) where
  Y := T.Y
  ok := T.ok
  M y b a := T.M y b.1 a.1 * if b.2 = a.2 then 1 else 0
  free y := by
    intro n b a hb ha
    exact (T.free y hb.1 ha.1).mul (h hb.2 ha.2)
  tp := by
    rintro ⟨a,c⟩ ⟨a',c'⟩
    by_cases e : c = c'
    · simpa [gram, Fintype.sum_prod_type, e, apply_ite (conj : ℂ → ℂ)] using T.tp a a'
    · simp [gram, Fintype.sum_prod_type, e, apply_ite (conj : ℂ → ℂ), Ne.symm e]

theorem act_spectator [DecidableEq C] (h : EqualWires C) (v : Ket A) (w : Ket C) (y : T.Y) :
    act ((T.spectator h).M y) (pairKet v w) = pairKet (act (T.M y) v) w := by
  apply PiLp.ext; intro b
  simp [pairKet, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]

abbrev push (e : C ≃ B)
    (h : ∀ {n} {a : Bits n → C}, wired a → wired (fun w => e (a w))) : Trial A C where
  Y := T.Y
  ok := T.ok
  M y b a := T.M y (e b) a
  free y := fun {_} {_} {_} hb ha => T.free y (h hb) ha
  tp i j := by
    refine Eq.trans ?_ (T.tp i j)
    exact Finset.sum_congr rfl fun y _ => e.sum_comp (fun b => conj (T.M y b i) * T.M y b j)

end Trial
end RankTransfer.Qubits.Distill
