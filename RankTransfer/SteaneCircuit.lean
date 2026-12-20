module

public import RankTransfer.Distill.Leaf
public import RankTransfer.Distill.Readout
public import RankTransfer.Assembly

/-!
Assemble the complete finite protocol. The parallel preservation proof
contracts the physical Clifford branches against an arbitrary stabilizer
input. No separability assumption on that input is required.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace RankTransfer.Qubits.Distill
open Pauli

variable {A Y : Type} [Fintype A] {d k B : ℕ}

theorem decode_parallel (M : Y → Bool → A → ℂ) (y : Words k Y) (v : Ket (Words k A)) :
    decode k (act (parallel (fun _ => M) y) v) =
    act (parallel (fun _ i => mm (tmat ()) (M i)) y) v := by
  apply PiLp.ext
  intro b
  simp only [decode, cols, act_apply, parallel, mm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.prod_sum (fun i c => tmat () (b i) c * M (y i) c (a i)), Finset.sum_mul]
  simp [Finset.prod_mul_distrib, mul_assoc]

theorem preserves {M : Y → Bool → Words B (Bits d) → ℂ}
    (h : ∀ y, Free (mm (tmat ()) (M y))) (k : ℕ) :
    ParallelFree (fun _ : Fin k => M) (grouped (blocks d) k B) (tRays k) := by
  rintro y _ ⟨_, ⟨s,hs,rfl⟩,rfl⟩
  unfold tRays
  rw [decode_parallel]
  apply Factor.ray
  apply Ports.sum
  intro m p a ha
  apply Factor.mul
  · exact Factor.prod _ (fun i => h (y i) (Wire.bit (p i)) (ha i))
  · apply rayFactor hs (a := fun w => regroup (k*B) d Bool
        (regroup k B (Bits d) (a w)))
    intro j
    exact ha j.divNat.divNat j.divNat.modNat j.modNat

theorem export_trial (T : Trial (Words B (Bits d)) Bool) (x : Q d) :
    ∃ (N : ℕ) (M : Fin N → Bool → Words B (Bits d) → ℂ),
      IsTP M ∧ (∀ k, ParallelFree (fun _ : Fin k => M) (grouped (blocks d) k B) (tRays k)) ∧
      prob M (copies B x) true = prob (output T) (copies B x) true := by
  let e := (Fintype.equivFin (T.Y × Bool)).symm
  refine ⟨_, fun i => output T (e i), ?_, preserves (fun i => output_free T (e i)), ?_⟩
  · intro i j
    exact (e.sum_comp (fun y => ∑ b, conj (output T y b i) * output T y b j)).trans
      (output_tp T i j)
  · exact e.sum_comp (fun y => ‖act (output T y) (copies B x) true‖^2)

end RankTransfer.Qubits.Distill

namespace RankTransfer.Qubits
open Pauli Steane Distill

/-- Leaf reduction, H twirl, a depth-n Steane tree, and first-success routing. -/
theorem steane_implementation (d : ℕ) : SteaneImplementation d := by
  intro x hx w path _ hn
  obtain ⟨a,b,z,p,hb,hba,hz,hs,ha,hp,hp1,T,ht⟩ := leaf x hx w path hn
  refine ⟨a,b,z,p,hb,hba,hz,hs,ha,hp,hp1,?_⟩
  intro n r hr
  let u := ((a+b)/2)^2
  obtain ⟨hl,hm,hu⟩ := uniform_gap (show 0 < 1-a by linarith)
    (show a ≤ 1 - (1-a) by linarith) hb hba hz hs
  obtain ⟨_,hi,_,_,hs1⟩ := iterate_bounds (hl.trans_le hm) hu n
  obtain ⟨D,_,hd⟩ := tree T x p u (sq_nonneg _) ht n
  let q := p^(7^n : ℕ) * success u n
  have hq : q ≤ 1 := (mul_le_of_le_one_right (pow_nonneg hp.le _) hs1).trans
    (pow_le_one₀ hp.le hp1)
  obtain ⟨U,he⟩ := retries D (copies _ x) (copies_unit hx _) q (Real.sqrt (iterate u n)) hd r hr
  obtain ⟨N,M,tp,free,e⟩ := export_trial (flatten U) x
  refine ⟨N,M,tp,free,e.trans_le ?_⟩
  apply Distill.error _ _ (copies_unit hx _) _ _ (pow_nonneg (sub_nonneg.mpr hq) r) hi
  rw [rho_flatten]
  exact he

end RankTransfer.Qubits
