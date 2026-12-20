module

public import RankTransfer.Distill.Trial
public import RankTransfer.Concentration

/-!
Resolve failures in the computational basis and reset them to zero.
A success leaves the register untouched and records a dummy zero.
We number the refined transcripts for use with Concentration.Runs.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace RankTransfer.Qubits.Distill
open Pauli

variable {d : ℕ}

def reset (keep : Bool) (z b a : Bits d) : ℂ :=
  if keep then
    if z = zeroWord d then (if b = a then 1 else 0) else 0
  else (if b = zeroWord d then 1 else 0) * if a = z then 1 else 0

theorem reset_tp (keep : Bool) : IsTP (reset (d := d) keep) := by
  intro i j
  cases keep <;> simp [gram, reset, apply_ite (conj : ℂ → ℂ), eq_comm]

theorem reset_free (keep : Bool) (z : Bits d) : Free (reset keep z) := by
  intro n b a hb ha
  cases keep
  · exact (bitEq hb (b := fun _ => zeroWord d) (fun _ => Wire.const _)).mul
      (bitEq ha (b := fun _ => z) (fun _ => Wire.const _))
  · simp only [reset, ite_true]
    split
    · exact bitEq hb ha
    · exact .const _

namespace Trial
variable {A : Type} [Fintype A] [DecidableEq A] [Ports A] (T : Trial A (Bits d))

abbrev index := (Fintype.equivFin (T.Y × Bits d)).symm

abbrev refineFlags : Trial A (Bits d) where
  Y := Fin (Fintype.card (T.Y × Bits d))
  M y := mm (reset (T.ok (T.index y).1) (T.index y).2) (T.M (T.index y).1)
  ok y := T.ok (T.index y).1
  tp i j := by
    have h := mm_tp T.tp (G := fun y => reset (T.ok y)) (fun y => reset_tp _) i j
    refine Eq.trans ?_ h
    exact T.index.sum_comp (fun y => ∑ b, conj (mm (reset (T.ok y.1) y.2) (T.M y.1) b i) *
      mm (reset (T.ok y.1) y.2) (T.M y.1) b j)
  free y := (reset_free _ _).mm (T.free _)

theorem refine_miss (y : T.refineFlags.Y) (h : ¬ T.refineFlags.ok y)
    (b : Bits d) (hb : b ≠ zeroWord d) (a : A) :
    T.refineFlags.M y b a = 0 := by
  change ¬ T.ok (T.index y).1 at h
  simp [mm, reset, h, hb]

private theorem kept (v : Ket A) (y : T.Y) (hy : T.ok y) (z : Bits d) :
    act (mm (reset (T.ok y) z) (T.M y)) v =
      if z = zeroWord d then act (T.M y) v else 0 := by
  rw [act_mm]
  apply PiLp.ext; intro b
  by_cases hz : z = zeroWord d <;> simp [reset, hy, hz]

theorem refine_output {v : Ket A} {u : Q d}
    (h : ∀ y, T.ok y → ∃ c : ℂ, act (T.M y) v = c • u)
    (y : T.refineFlags.Y) (hy : T.refineFlags.ok y) :
    ∃ c : ℂ, act (T.refineFlags.M y) v = c • u := by
  change T.ok (T.index y).1 = true at hy
  change ∃ c : ℂ, act (mm (reset (T.ok (T.index y).1) (T.index y).2) (T.M _)) v = c • u
  rw [T.kept v _ hy]
  split
  · exact h _ hy
  · exact ⟨0, (zero_smul _ u).symm⟩

theorem refine_mass (v : Ket A) :
    (∑ y, if T.refineFlags.ok y then ‖act (T.refineFlags.M y) v‖^2 else 0) =
      ∑ y, if T.ok y then ‖act (T.M y) v‖^2 else 0 := by
  refine Eq.trans (T.index.sum_comp (fun y => if T.ok y.1 then
    ‖act (mm (reset (T.ok y.1) y.2) (T.M y.1)) v‖^2 else 0)) ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : T.ok y
  · simp only [T.kept v y hy]
    simp [hy, apply_ite (fun x : Q d => ‖x‖), ite_pow]
  · simp [hy]

end Trial
end RankTransfer.Qubits.Distill
