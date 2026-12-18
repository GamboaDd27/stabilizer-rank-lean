module

public import RankTransfer.FromHalf

/-! The reverse implication, including the change of indexing for one-wire
blocks. The main equivalence has three explicit stabilizer/circuit hypotheses. -/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits
open Pauli

theorem t_unit : ‖copies 1 magic‖ = 1 := by
  have h := decode_sq (origin 1)
  rw [decode_origin, origin_norm] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h

theorem t_nonstabilizer (laws : Laws Ray) : ¬ Ray 1 (copies 1 magic) := by
  intro h
  let z := zeroWord 1
  let o : Bits 1 := fun _ => true
  let w := H 0 (copies 1 magic)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : 0 < Real.sqrt 2 := by positivity
  have hw (a : Bits 1) :
      w a = ((↑(Real.sqrt 2) : ℂ)/2 + signBit true (a 0) * ((1 + Complex.I)/2)) /
        (↑(Real.sqrt 2) : ℂ) := by
    simp [w, H, copies, tensor, magic, tmat, signBit]
  have h₀ : ‖w z‖ ^ 2 = (2 + Real.sqrt 2) / 4 := by
    rw [hw, norm_div, div_pow, ← Complex.normSq_eq_norm_sq, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, hsq, Complex.normSq_apply]
    simp [z, zeroWord, signBit]
    nlinarith
  have h₁ : ‖w o‖ ^ 2 = (2 - Real.sqrt 2) / 4 := by
    rw [hw, norm_div, div_pow, ← Complex.normSq_eq_norm_sq, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, hsq, Complex.normSq_apply]
    simp [o, signBit]
    nlinarith
  have hz : w z ≠ 0 := by intro e; rw [e, norm_zero] at h₀; nlinarith
  have ho : w o ≠ 0 := by intro e; rw [e, norm_zero] at h₁; nlinarith
  have he := laws.flat 1 w (Ray.had 0 h) z o hz ho
  rw [he] at h₀
  linarith

theorem half_attained (m : ℕ) : Approx (Ray m) (halfRank m) (1/2) (copies m magic) :=
  chi_attained (S := Ray) (fun _ a => Ray.basis a) (by norm_num) _

theorem half_of_all (laws : Laws Ray) (all : AllHard) : THard := by
  obtain ⟨c, hc, n₀, h⟩ := all 1 (by decide) _ t_unit (t_nonstabilizer laws)
  obtain ⟨n₁, h₁⟩ := eventually_five (show 0 < c/2 by positivity)
  refine ⟨c/2, by positivity, max n₀ n₁, ?_⟩
  intro m hm
  obtain ⟨h₀m, h₁m⟩ := max_le_iff.mp hm
  have hr : Approx (Ray (m*1)) (halfRank m) (1/2) (copies (m*1) magic) := by
    rw [Nat.mul_one]
    exact half_attained m
  have hm' : chi (blocks 1 m) (1/2) (copies m (copies 1 magic)) ≤ halfRank m :=
    Nat.sInf_le (s := {r | Approx (blocks 1 m) r (1/2) (copies m (copies 1 magic))}) hr.group
  apply le_trans _ ((h m h₀m (1/2) (by norm_num) (by norm_num)).trans (Nat.cast_le.mpr hm'))
  rw [show c * (m : ℝ) = c/2*m + c/2*m by ring, Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  have h5 := h₁ m h₁m
  nlinarith

/-- No T-fidelity estimate, tensor-geometry theorem or rank lower bound is
assumed here. The operational and stabilizer laws remain explicit inputs. -/
theorem hardness_iff (laws : Laws Ray) (drop : ∀ d, SliceClosed (blocks d))
    (realize : ∀ d, SteaneImplementation d) : THard ↔ AllHard :=
  ⟨all_of_half laws drop realize, half_of_all laws⟩

end RankTransfer.Qubits
