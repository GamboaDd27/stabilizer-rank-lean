module

public import RankTransfer.ParityBatch
public import RankTransfer.ParityState

/-!
Proposition 10 on the actual face-center ket. Only at the output do we
write the amplitudes in translated T coordinates. The change of basis
is undone in the definition of tRays.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits
open Pauli Flagged Concentration

namespace Parity

def encode (n : ℕ) : Q n ≃ₗ[ℂ] Q n :=
  (LinearEquiv.ofInjectiveEndo (decode n) (by
    intro v w h
    have he := decode_sq (v-w)
    rw [map_sub, h, sub_self, norm_zero, zero_pow (by decide)] at he
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith)))).symm

theorem decode_encode (n : ℕ) (v : Q n) :
    decode n (encode n v) = v := (encode n).symm_apply_apply v

theorem encode_sq (n : ℕ) (v : Q n) :
    ‖encode n v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [← decode_sq, decode_encode]

theorem encode_copies (n : ℕ) (t : Ket Bool) :
    encode n (copies n (act (tmat ()) t)) = copies n t := by
  apply (encode n).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change copies n (act (tmat ()) t) = decode n (copies n t)
  apply PiLp.ext
  intro b
  exact (parallel_entry (fun _ : Fin n => tmat) (fun _ => t) (fun _ => ()) b).symm

theorem flatten (n : ℕ) : permute (singles n) (copies n faceKet) = copies n input := by
  apply PiLp.ext
  intro w
  rfl

theorem assemble {s : ℝ} {t : Ket Bool} (ht : ‖t‖ = 1)
    (he : ‖t true‖ ^ 2 = Face.infidelity) (hs : s = Face.output.t)
    (T : Trial 8 input (act (tmat ()) t) s) (n : ℕ) :
    Nonempty (Face.Runs (blocks 1) tRays faceKet n) := by
  have hu : ‖act (tmat ()) t‖ = 1 := by
    have h := tmat_tp.complete t
    rw [Fintype.sum_unique, ht] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp h
  obtain ⟨D, hd⟩ := repeat_trial T n
  let K := fun y : Words n (Fin T.outcomes) =>
    (encode (count T.ok y)).toLinearMap.comp ((D.K y).comp (permute (singles (n*8))))
  have ho (y : Words n (Fin T.outcomes)) :
      K y (copies (n*8) faceKet) = (∏ i, T.coeff (y i)) • copies (count T.ok y) t := by
    change encode _ (D.K y (permute _ (copies _ faceKet))) = _
    rw [flatten, hd, map_smul, encode_copies]
  refine ⟨{
    outcomes := T.outcomes
    ok := T.ok
    p := fun y => ‖T.coeff y‖ ^ 2
    total := get_total T input_unit hu
    success := T.hit.trans hs
    t := t
    unit := ht
    err := he
    K := K
    complete := ?_
    free := ?_
    law := ?_
    out := fun y => ⟨_, ho y⟩ }⟩
  · intro v
    refine Eq.trans ?_ ((D.complete (permute (singles (n*8)) v)).trans (permute_sq _ _))
    exact Finset.sum_congr rfl fun y _ =>
      encode_sq _ (D.K y (permute (singles (n*8)) v))
  · intro y v h
    change Ray _ (decode _ (encode _ (D.K y (permute _ v))))
    rw [decode_encode]
    exact D.free _ _ (blocks_one.mp h)
  · intro y
    rw [ho, norm_smul, copies_unit ht, mul_one, norm_prod, Finset.prod_pow]

end Parity

open Parity

theorem face_runs (n : ℕ) :
    Nonempty (Face.Runs (blocks 1) tRays faceKet n) := by
  obtain ⟨c, t, ht, he, ha, hs⟩ := translated
  have A : Tree input 8 (c • act (tmat ()) t) := ha ▸ eight input
  exact assemble ht he hs (herald c A) n

end RankTransfer.Qubits
