module

public import RankTransfer.CCZ.Qubit

/-!
Reduce each input block by a complete measurement that contains a
chosen non-stabilizer path. The exact eight-copy protocol accepts
only if all eight reductions return the designated transcript.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace RankTransfer.Qubits.Concentrate
open Pauli Distill Concentration

variable {d : ℕ} (T : Trial (Bits d) Bool) (z : T.Y)

open Classical in
abbrev reducedTrial : Trial (Words 8 (Bits d)) Triple :=
  { (T.batch 8).seq trial with
    ok := fun y => if y.1 = (fun _ => z) then trial.ok y.2 else false }

theorem prepared {x : Q d} {v : Ket Bool} {c : ℂ}
    (he : act (T.M z) x = c • v) (y : trial.Y) :
    act ((reducedTrial T z).M (fun _ => z,y)) (copies 8 x) =
      c^8 • act (trial.M y) (copies 8 v) := by
  have e : act ((T.batch 8).M (fun _ => z)) (copies 8 x) = c^8 • copies 8 v := by
    apply PiLp.ext; intro b
    refine (parallel_entry (fun _ => T.M) (fun _ => x) (fun _ => z) b).trans ?_
    simp [he, copies, tensor, Finset.prod_mul_distrib]
  change act (mm (trial.M y) ((T.batch 8).M (fun _ => z))) _ = _
  rw [act_mm, e, map_smul]

theorem reduced_mass {x : Q d} {v : Ket Bool} {c : ℂ}
    (he : act (T.M z) x = c • v) :
    (∑ y, if (reducedTrial T z).ok y then
      ‖act ((reducedTrial T z).M y) (copies 8 x)‖^2 else 0) =
      (‖c‖^2)^8 * probability v := by
  classical
  change (∑ y : Words 8 T.Y × trial.Y,
    if (if y.1 = (fun _ => z) then trial.ok y.2 else false) then
      ‖act ((reducedTrial T z).M y) (copies 8 x)‖^2 else 0) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  unfold probability
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (fun _ => z)]
  · rw [ite_eq_left rfl, prepared T z he, norm_smul, mul_pow, norm_pow, pow_right_comm]
    split <;> simp
  · intro i _ hi
    simp [hi]
  · simp

theorem reduced_output {x : Q d} {v : Ket Bool} {c : ℂ}
    (he : act (T.M z) x = c • v) (y : (reducedTrial T z).Y) (hy : (reducedTrial T z).ok y) :
    ∃ a : ℂ, act ((reducedTrial T z).M y) (copies 8 x) = a • ccz := by
  classical
  obtain ⟨w,y⟩ := y
  change (if w = (fun _ => z) then trial.ok y else false) = true at hy
  split at hy
  next h =>
    subst w
    rw [prepared T z he, exact_output v y hy, smul_smul]
    exact ⟨_,rfl⟩
  · contradiction

theorem local_path {x : Q d} (hd : 0 < d) (hx : ‖x‖ = 1) (hn : ¬ Ray d x) :
    ∃ (U : Trial (Bits d) Bool) (y : U.Y) (c : ℂ) (v : Ket Bool),
      act (U.M y) x = c • v ∧ 0 < ‖c‖^2 ∧ ‖c‖^2 ≤ 1 ∧ ‖v‖ = 1 ∧ ¬ Ray 1 (liftOne v) := by
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨w,path,_,hw⟩ := Pauli.reduce pauli_laws d x hn
    obtain ⟨U,y,a,ha,he⟩ := realize_path path
    let t := act (U.M y) x
    have hnt : ¬ Ray 1 (liftOne t) := by
      intro h
      apply hw
      have e : liftOne t = a • w := by
        unfold t; rw [he]
        change a • liftOne (single w) = _
        rw [lift_single]
      rw [e] at h
      simpa only [inv_smul_smul₀ ha] using Ray.scale a⁻¹ h
    have ht : t ≠ 0 := by
      intro h; apply hnt; rw [h]; exact Clifford.zero_ray _
    have hc : (‖t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ht)
    refine ⟨U,y,‖t‖,(‖t‖ : ℂ)⁻¹ • t, (smul_inv_smul₀ hc t).symm, ?_, ?_, ?_, ?_⟩
    · exact pow_pos (norm_pos_iff.mpr hc) 2
    · have hm := U.tp.complete x
      rw [hx, one_pow] at hm
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact (Finset.single_le_sum (f := fun i => ‖act (U.M i) x‖^2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ y)).trans_eq hm
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht)]
    · intro h
      change Ray 1 ((‖t‖ : ℂ)⁻¹ • liftOne t) at h
      exact hnt (by simpa only [smul_inv_smul₀ hc] using Ray.scale (‖t‖ : ℂ) h)

end RankTransfer.Qubits.Concentrate
