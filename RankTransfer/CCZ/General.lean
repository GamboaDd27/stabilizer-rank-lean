module

public import RankTransfer.CCZ.Trial
public import RankTransfer.Distill.Repetition

/-!
Rizzo and Leone's eight-copy formula for an arbitrary pure qubit.
The three retained joint syndromes cycle the roles of X, Y and Z.
Each has four odd Walsh outcomes, including possible zero branches.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace RankTransfer.Qubits.Concentrate
open Pauli Distill Complex Concentration

open Parity (bloch trace_eq)

theorem turn_bloch (v : Ket Bool) :
    bloch (act turn v) = ⟨(bloch v).t, (bloch v).y, (bloch v).z, (bloch v).x⟩ := by
  have e : turn = mm s2 h2 := by funext b a; simp [turn, mm, s2, id2]
  rw [e, act_mm, s_bloch, h_bloch]
  simp

theorem sphere (v : Ket Bool) :
    (bloch v).x^2 + (bloch v).y^2 + (bloch v).z^2 = (bloch v).t^2 := by
  simp [bloch, Complex.sq_norm, Complex.normSq_apply]
  ring

def orient (s : Bool × Bool) (v : Ket Bool) :=
  if s.1 then (if s.2 then act turn (act turn v) else act turn v) else v

private theorem rotate_copies (v : Ket Bool) :
    act (eight turn) (copies 8 v) = copies 8 (act turn v) := by
  apply PiLp.ext; intro b
  exact parallel_entry (fun _ : Fin 8 => fun _ : Unit => turn) (fun _ => v) (fun _ => ()) b

theorem exact_output (v : Ket Bool) (y : trial.Y) (hy : trial.ok y) :
    act (trial.M y) (copies 8 v) = signal (orient y.1 v) • ccz := by
  obtain ⟨s,r⟩ := y
  obtain ⟨hs,hr⟩ := Bool.and_eq_true_iff.mp hy
  change act (mm (secondStage.M r) (firstMap s)) _ = _
  rw [act_mm]
  rcases s with ⟨_ | _, _ | _⟩
  · contradiction
  · exact output _ _ hr
  · rw [firstMap, act_mm _ (eight turn), rotate_copies, output _ _ hr]; rfl
  · rw [firstMap, act_mm _ (eight turn), rotate_copies, act_mm _ (eight turn), rotate_copies, output _ _ hr]; rfl

def probability (v : Ket Bool) :=
  ∑ y, if trial.ok y then ‖act (trial.M y) (copies 8 v)‖^2 else 0

theorem syndrome_sum (v : Ket Bool) :
    probability v = 4 * (‖signal v‖^2 + ‖signal (act turn v)‖^2 +
      ‖signal (act turn (act turn v))‖^2) := by
  have e (y : trial.Y) : (if trial.ok y then ‖act (trial.M y) (copies 8 v)‖^2 else 0) =
      if trial.ok y then ‖signal (orient y.1 v)‖^2 else 0 := by
    split
    next h => rw [exact_output _ _ h, norm_smul, ccz_unit, mul_one]
    · rfl
  unfold probability
  simp_rw [e]
  change (∑ y : (Bool × Bool) × Triple, if (y.1.1 || y.1.2) && parity y.2 then
    ‖signal (orient y.1 v)‖^2 else 0) = _
  simp only [Fintype.sum_prod_type, Code.triples, Fintype.sum_bool]
  simp [orient, parity]
  ring

theorem product_probability {v : Ket Bool} (hv : ‖v‖ = 1) :
    probability v = (1 - (bloch v).x^2) * (1 - (bloch v).y^2) * (1 - (bloch v).z^2) := by
  have hs := sphere v
  rw [trace_eq, hv, one_pow, one_pow] at hs
  rw [syndrome_sum]
  simp only [signal_sq, turn_bloch, trace_eq, hv, one_pow]
  linear_combination -(1 - (bloch v).x^2) * (1 - (bloch v).y^2) * (1 - (bloch v).z^2) / 2 * hs

theorem probability_eq {v : Ket Bool} (hv : ‖v‖ = 1) :
    probability v = success8 (bloch v).x (bloch v).y (bloch v).z := by
  have hs := sphere v
  rw [trace_eq, hv, one_pow, one_pow] at hs
  rw [product_probability hv, success8]
  set a := (bloch v).x
  set b := (bloch v).y
  set c := (bloch v).z
  rw [show (6:ℕ) = 2*3 by decide, pow_mul, pow_mul, pow_mul]
  rw [show c^2 = 1 - a^2 - b^2 by linarith]
  ring

end RankTransfer.Qubits.Concentrate
