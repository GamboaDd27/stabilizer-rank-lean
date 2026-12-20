module

public import RankTransfer.Distill.Code
public import RankTransfer.Steane

/-!
Exact weight enumerators for the retained syndrome and their consequence
for a full tree of independent seven-to-one steps.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits.Distill
open Complex Steane

def axis (s : ℂ) (b c : Bool) : ℂ :=
  if b = c then (1 + signBit b true * s)/2 else s/2

namespace Code

def weights (R : Bool → Bool → ℂ) (b c : Bool) :=
  ∑ i, ∑ j, ∏ k, R (enc b i (zeroWord 3) k) (enc c j (zeroWord 3) k)

private theorem coset (b : Bool) (i : Bits 3) (k : Fin 7) :
    enc b i (zeroWord 3) k = (b ^^ enc false i (zeroWord 3) k) := by
  have h : ∀ a x y z : Bool, ∀ l : Fin 7,
      enc a ![x,y,z] (zeroWord 3) l = (a ^^ enc false ![x,y,z] (zeroWord 3) l) := by decide
  rw [← triple i]
  exact h _ _ _ _ _

-- The 64 pairs of simplex words split into the zero pair, seven equal
-- nonzero pairs, seven in each one-zero class, and 42 other pairs.
set_option maxHeartbeats 850000 in
private theorem enumerator (R : Bool → Bool → ℂ) :
    weights R false false =
    let A := R false false
    let B := R false true
    let C := R true false
    let D := R true true
    A^7 + 7*A^3*(D^4+B^4+C^4) + 42*A*D^2*B^2*C^2 := by
  simp only [weights, triples, Fintype.sum_bool]
  simp [Fin.prod_univ_succ, enc, zeroWord]
  ring

theorem polynomial (s : ℂ) (b c : Bool) :
    weights (axis s) b c =
    let D := 1+14*(s^2)^2
    let N := s^2*(7+8*(s^2)^2)
    if b = c then (D + signBit b true * s * N)/16 else s*N/16 := by
  have e : weights (axis s) b c =
      weights (fun i j => axis s (b ^^ i) (c ^^ j)) false false := by
    unfold weights
    simp only [← coset]
  rw [e, enumerator]
  cases b <;> cases c <;> simp [axis, signBit] <;> ring

end Code

variable {A : Type} [Fintype A] [DecidableEq A] [Ports A]

theorem steane_step (T : Trial A Bool) (v : Ket A) (q u : ℝ) (hu : 0 ≤ u)
    (h : ∀ b c, T.rho v b c = q * axis (Real.sqrt u) b c) (b c : Bool) :
    ((T.batch 7).seq Code.decoder).rho (copies 7 v) b c =
    ↑(q^7 * accept u) * axis (Real.sqrt (step u)) b c := by
  rw [Trial.rho_seq, Code.accepted]
  have e (i j : Bits 7) : (T.batch 7).rho (copies 7 v) i j =
      (q : ℂ)^7 * ∏ k, axis (Real.sqrt u) (i k) (j k) := by
    simp [Trial.rho_batch, h, Finset.prod_mul_distrib]
  simp_rw [e, ← Finset.mul_sum]
  change (q : ℂ)^7 * Code.weights (axis (Real.sqrt u)) b c / 8 = _
  have hd := den_pos u
  have hn : 0 ≤ num u := by unfold num; positivity
  have he : Real.sqrt (step u) = Real.sqrt u * (num u / den u) := by
    rw [step, Real.sqrt_mul hu, Real.sqrt_sq (by positivity)]
  have hs : (Real.sqrt u : ℂ)^2 = u := by rw [← ofReal_pow, Real.sq_sqrt hu]
  have hne : (den u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd.ne'
  rw [Code.polynomial, hs, he]
  simp only [axis, accept, ofReal_mul, ofReal_div, ofReal_pow, ofReal_ofNat]
  split <;> field_simp <;> simp [den, num] <;> ring

/-- Reassemble a flat input register without any qubit measurements. -/
def flatten {k m : ℕ} (T : Trial (Words k (Words m A)) Bool) :
    Trial (Words (k*m) A) Bool :=
  T.pull (regroup k m A).symm (by intro n a ha i j; exact ha (finProdFinEquiv (i,j)))

theorem rho_flatten {k m : ℕ} (T : Trial (Words k (Words m A)) Bool) (v : Ket A) :
    (flatten T).rho (copies (k*m) v) = T.rho (copies k (copies m v)) := by
  refine Trial.rho_pull T (regroup k m A).symm (by intro n a ha i j; exact ha (finProdFinEquiv (i,j))) _ _ ?_
  intro a
  rw [← regroup_copies]
  simp [permute]

/-- Every internal node requires all seven child flags and its own zero syndrome. -/
theorem tree (T : Trial A Bool) (v : Ket A) (p u : ℝ) (hu : 0 ≤ u)
    (h : ∀ b c, T.rho v b c = p * axis (Real.sqrt u) b c) (n : ℕ) :
    ∃ D : Trial (Words (7^n) A) Bool, 0 ≤ iterate u n ∧
      ∀ b c, D.rho (copies _ v) b c =
        ↑(p^(7^n : ℕ) * success u n) * axis (Real.sqrt (iterate u n)) b c := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine ⟨T.one, hu, ?_⟩
    rw [Trial.rho_one]
    simpa [success, iterate] using h
  | succ n ih =>
    obtain ⟨D,hi,hd⟩ := ih
    rw [pow_succ']
    refine ⟨flatten ((D.batch 7).seq Code.decoder), ?_, ?_⟩
    · rw [iterate, step]; positivity
    intro b c
    rw [rho_flatten, steane_step _ _ _ _ hi hd, iterate, success, mul_pow, ← pow_mul,
      Nat.mul_comm (7^n) 7, mul_assoc]

end RankTransfer.Qubits.Distill
