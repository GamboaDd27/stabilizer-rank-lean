module

public import RankTransfer.Distill.PathSum

/-!
Finite stabilizer instruments with a classical success flag. The matrix
of successful outputs is unnormalized, so the same tensor rule applies at
every node, including when a branch has zero weight.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace RankTransfer.Qubits.Distill

/-- The transcript records every measurement. Only `ok` controls postselection in `rho`. -/
structure Trial (A B : Type) [Fintype A] [DecidableEq A] [Ports A] [Fintype B] [Ports B] where
  Y : Type
  [fin : Fintype Y]
  M : Y → B → A → ℂ
  ok : Y → Bool
  tp : IsTP M
  free : ∀ y, Free (M y)

attribute [instance] Trial.fin

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Ports A]
  [Fintype B] [DecidableEq B] [Ports B] [Fintype C] [Ports C]
  [Fintype D] [DecidableEq D] [Ports D]

def mm (G : C → B → ℂ) (F : B → A → ℂ) (c : C) (a : A) := ∑ b, G c b * F b a

omit [DecidableEq A] [DecidableEq B] in
theorem Free.mm {G : C → B → ℂ} {F : B → A → ℂ} (hg : Free G) (hf : Free F) :
    Free (mm G F) := by
  intro n c a hc ha
  unfold Distill.mm
  apply Ports.sum
  intro m p b hb
  exact (hg (Ports.rename hc p) hb).mul (hf hb (Ports.rename ha p))

omit [Ports A] [Ports B] [Ports C] [Fintype A] in
theorem mm_tp {Y Z : Type} [Fintype Y] [Fintype Z] {F : Y → B → A → ℂ} {G : Y → Z → C → B → ℂ}
    (hf : IsTP F) (hg : ∀ y, IsTP (G y)) : IsTP (fun y : Y × Z => mm (G y.1 y.2) (F y.1)) := by
  intro i j
  refine Eq.trans ?_ (hf i j)
  rw [gram, gram, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [mm, map_sum, map_mul, Finset.sum_mul_sum]
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  calc
    _ = ∑ b, gram (G y) a b * (conj (F y a i) * F y b j) := by
      simp only [gram, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ =>
        Finset.sum_congr rfl fun c _ => ?_
      ring
    _ = _ := by simp [hg y a]

omit [Ports A] [Ports B] [Ports C] [Fintype C] [DecidableEq A] [DecidableEq B] in
theorem act_mm (G : C → B → ℂ) (F : B → A → ℂ) (v : Ket A) :
    act (mm G F) v = act G (act F v) := by
  apply PiLp.ext
  intro c
  simp only [act_apply, mm, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

def block (q : Bool) : ℂ := if q then 1 else 0

def evolve (N : B → A → ℂ) (ρ : A → A → ℂ) (b c : B) :=
  ∑ i, ∑ j, N b i * conj (N c j) * ρ i j

namespace Trial
variable (T : Trial A B)

/-- Sum of the unnormalized outer products on successful transcripts. -/
def rho (v : Ket A) (b c : B) : ℂ :=
  ∑ y, block (T.ok y) * act (T.M y) v b * conj (act (T.M y) v c)

def seq (U : Trial B C) : Trial A C where
  Y := T.Y × U.Y
  M y := mm (U.M y.2) (T.M y.1)
  ok y := T.ok y.1 && U.ok y.2
  tp := mm_tp T.tp (G := fun _ => U.M) (fun _ => U.tp)
  free y := (U.free y.2).mm (T.free y.1)

theorem rho_seq (U : Trial B C) (v : Ket A) (b c : C) :
    (T.seq U).rho v b c = ∑ z, block (U.ok z) * evolve (U.M z) (T.rho v) b c := by
  have e (x y) : block (x && y) = block x * block y := by cases x <;> cases y <;> simp [block]
  change (∑ y : T.Y × U.Y, block (T.ok y.1 && U.ok y.2) *
    act (mm (U.M y.2) (T.M y.1)) v b * conj (act (mm (U.M y.2) (T.M y.1)) v c)) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [e, act_mm, evolve, rho, act_apply (U.M _), map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
  ring

open Classical in
abbrev batch (k : ℕ) : Trial (Words k A) (Words k B) where
  Y := Words k T.Y
  M := parallel (fun _ => T.M)
  ok y := decide (∀ i, T.ok (y i))
  tp := parallel_tp _ (fun _ => T.tp)
  free y := by
    intro n b a hb ha
    exact Factor.prod _ (fun i => T.free (y i) (hb i) (ha i))

omit [DecidableEq B] in
theorem rho_batch (k : ℕ) (v : Ket A) (b c : Words k B) :
    (T.batch k).rho (copies k v) b c = ∏ i, T.rho v (b i) (c i) := by
  have he (y : Words k T.Y) : block ((T.batch k).ok y) = ∏ i, block (T.ok (y i)) := by
    simp [block, Fintype.prod_boole]
  unfold rho
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [he, Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← map_prod]
  unfold copies
  rw [← parallel_entry (fun _ => T.M), ← parallel_entry (fun _ => T.M)]

abbrev pull (e : D ≃ A) (h : ∀ {n} {a : Bits n → D}, wired a → wired (fun w => e (a w))) :
    Trial D B where
  Y := T.Y
  M y b a := T.M y b (e a)
  ok := T.ok
  tp i j := by
    change gram T.M (e i) (e j) = _
    rw [T.tp]
    exact if_congr e.injective.eq_iff rfl rfl
  free y := fun {_} {_} {_} hb ha => T.free y hb (h ha)

omit [DecidableEq B] in
theorem act_pull (e : D ≃ A)
    (h : ∀ {n} {a : Bits n → D}, wired a → wired (fun w => e (a w)))
    (v : Ket D) (u : Ket A) (hu : ∀ a, v a = u (e a)) (y : T.Y) :
    act ((T.pull e h).M y) v = act (T.M y) u := by
  apply PiLp.ext; intro b
  rw [act_apply, act_apply, ← e.sum_comp (fun a => T.M y b a * u a)]
  simp only [hu]

omit [DecidableEq B] in
theorem rho_pull (e : D ≃ A) (h : ∀ {n} {a : Bits n → D}, wired a → wired (fun w => e (a w)))
    (v : Ket D) (u : Ket A) (hu : ∀ a, v a = u (e a)) :
    (T.pull e h).rho v = T.rho u := by
  funext b c
  exact Finset.sum_congr rfl fun y _ => by rw [T.act_pull e h v u hu]

def one : Trial (Words 1 A) B :=
  T.pull (Equiv.funUnique (Fin 1) A) (by intro n a ha; exact ha 0)

omit [DecidableEq B] in
theorem rho_one (v : Ket A) : T.one.rho (copies 1 v) = T.rho v := by
  refine T.rho_pull (Equiv.funUnique (Fin 1) A) (by intro n a ha; exact ha 0) _ _ ?_
  intro a
  simp [copies, tensor]

end Trial
end RankTransfer.Qubits.Distill
