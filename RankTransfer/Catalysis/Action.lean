module

public import RankTransfer.Catalysis.Gate

/-!
Both outcomes of the catalyst measurement produce three exact T states.
The scalar is the corresponding amplitude of one T state.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace RankTransfer.Qubits.Catalysis
open Pauli Distill Complex Concentration

open Concentrate (Triple parity triple_cases hadScale hadScale_cube)

def joint {A : Type} [Fintype A] (v : Ket A) : Ket (Bool × A) :=
  WithLp.toLp 2 fun i => magic i.1 * v i.2

private theorem mix_ccz (a b c : Bool) :
    (∑ u, mix c u * ccz ![a,b,u]) = sPhase (a && b) * ccz ![a,b,c] := by
  cases a <;> cases b <;> cases c <;> simp [ccz, mix, sPhase, signBit] <;> ring_nf <;> rw [I_sq] <;> ring

private theorem raw_action (s : Four) :
    (∑ i, raw s i * joint ccz i) =
      magic s.1 * (∑ u, mix (s.2 2) u * ccz ![s.2 0,s.2 1,u]) := by
  simp only [Fintype.sum_prod_type, Code.triples]
  cases hx : s.2 0 <;> cases hy : s.2 1 <;> simp [raw, id2, hx, hy, joint] <;> ring

private def root : ℂ := hadScale * (1+I)
private def tphase (b : Bool) := if b then root else 1

private theorem magic_eq (b : Bool) : magic b = hadScale * tphase b := by
  cases b <;> simp [magic, tmat, signBit, hadScale, tphase, root]
  ring_nf
  rw [sqrt2sq]; ring

private theorem ccz_eq (b : Triple) :
    ccz b = hadScale^3 * signBit (b 0 && b 1) (b 2) := by
  rw [hadScale_cube, mul_comm, ← div_eq_mul_inv]
  rfl

private theorem phase_identity (t : Bool) (b : Triple) :
    let s := relabel (t,b)
    phaseFix t b * (tphase s.1 * (sPhase (s.2 0 && s.2 1) *
      signBit (s.2 0 && s.2 1) (s.2 2))) =
      tphase t * (tphase (b 0) * (tphase (b 1) * tphase (b 2))) := by
  have h₂ : root^2 = I := by
    unfold root hadScale
    ring_nf
    rw [sqrt2sq, I_sq]; ring
  have h₃ : root^3 = I*root := by rw [pow_succ, h₂]
  have h₄ : root^4 = -1 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, h₂, I_sq]
  obtain ⟨a,b,c,rfl⟩ := triple_cases b
  cases t <;> cases a <;> cases b <;> cases c <;>
    simp [relabel, phaseFix, parity, sPhase, tphase, signBit] <;>
    ring_nf <;> norm_num [h₂, h₃, h₄, I_sq]

theorem step_output (t : Bool) :
    act (step t) (joint ccz) = magic t • copies 3 magic := by
  apply PiLp.ext; intro b
  rw [act_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [step, mul_assoc, ← Finset.mul_sum]
  rw [raw_action, mix_ccz]
  have hp := phase_identity t b
  simp only [copies, tensor, WithLp.ofLp_toLp, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one,
    magic_eq, ccz_eq]
  rw [Code.triple]
  change _ = hadScale * tphase t * (hadScale * tphase (b 0) *
    (hadScale * tphase (b 1) * (hadScale * tphase (b 2))))
  linear_combination hadScale^4 * hp

end RankTransfer.Qubits.Catalysis
