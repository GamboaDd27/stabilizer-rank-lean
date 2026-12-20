module

public import RankTransfer.Catalysis.Wiring

/-!
Deterministic catalysis for an arbitrary number of CCZ blocks.
Every transcript has the correct tensor power, up to its scalar.
All measurements are retained in the completeness proof.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace RankTransfer.Qubits.Catalysis
open Pauli Distill Complex Concentration

open Concentrate (Triple)
variable {j l : ℕ}

abbrev initial : Trial (Source 0) (Bits 1) where
  Y := Unit
  M _ b a := id2 (b 0) a.1
  ok _ := true
  tp := by
    rintro ⟨a,x⟩ ⟨b,y⟩
    rw [gram, Fintype.sum_unique,
      ← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm (fun z => conj (id2 (z 0) a) * id2 (z 0) b)]
    simp [Subsingleton.elim x y, Equiv.funUnique, id2, apply_ite (conj : ℂ → ℂ), eq_comm]
  free _ := fun {_} {_} {_} hb ha => Wire.delta (hb 0) ha.1

abbrev gateTrial : Trial Four Triple where
  Y := Bool
  M := step
  ok _ := true
  tp := step_tp
  free := step_free

abbrev front (j : ℕ) :=
  (gateTrial.spectator (eq_words (eq_bits 3) j)).pull (headCCZ j) (wired_head j)

abbrev extend (T : Trial (Source j) (Bits l)) :=
  ((T.spectator (eq_bits 2)).pull (recycle j) (wired_recycle j)).push (twoWires l) (wired_two l)

theorem front_ok (j : ℕ) (t : Bool) :
    act ((front j).M t) (start (j+1)) =
      magic t • pairKet (copies 3 magic) (copies j ccz) := by
  unfold front
  rw [Trial.act_pull _ _ _ _ _ (split_start j), Trial.act_spectator]
  change pairKet (act (step t) (joint ccz)) _ = _
  rw [step_output]
  apply PiLp.ext; intro b
  simp [pairKet, mul_assoc]

theorem extend_ok (T : Trial (Source j) (Bits l)) (y : T.Y) {c : ℂ}
    (hc : act (T.M y) (start j) = c • copies l magic) :
    act ((extend T).M y) (pairKet (copies 3 magic) (copies j ccz)) = c • copies (l+2) magic := by
  let V := (T.spectator (eq_bits 2)).pull (recycle j) (wired_recycle j)
  change permute (twoWires l) (act (V.M y) _) = _
  unfold V
  rw [Trial.act_pull _ _ _ _ _ (split_recycle j), Trial.act_spectator, hc]
  apply PiLp.ext; intro b
  rw [PiLp.smul_apply, split_two]
  simp [permute, pairKet, mul_assoc]

/-- One catalyst suffices even when the number of successes is zero. -/
theorem chain (j : ℕ) :
    ∃ T : Trial (Source j) (Bits (2*j+1)),
      ∀ y, ∃ c : ℂ, act (T.M y) (start j) = c • copies (2*j+1) magic := by
  induction j with
  | zero =>
    refine ⟨initial, fun _ => ⟨1, ?_⟩⟩
    rw [one_smul]
    apply PiLp.ext; intro b
    simp [start, joint, id2, Fintype.sum_prod_type, copies, tensor, Words]
  | succ j ih =>
    obtain ⟨T,hT⟩ := ih
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega]
    refine ⟨(front j).seq (extend T), ?_⟩
    rintro ⟨t,y⟩
    obtain ⟨c,hc⟩ := hT y
    refine ⟨magic t * c, ?_⟩
    change act (mm ((extend T).M y) ((front j).M t)) _ = _
    rw [act_mm, front_ok, map_smul, extend_ok T y hc, smul_smul]

end RankTransfer.Qubits.Catalysis
