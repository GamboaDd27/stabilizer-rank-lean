module

public import RankTransfer.Distill.Survivors
public import RankTransfer.Distill.Reset
public import RankTransfer.Distill.Measurement

/-!
Export a complete trial with an exact success ket to independent
repetitions. The same map acts on the true input and on any
approximant, including superpositions across different blocks.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits.Distill
open Pauli Flagged

open Survivors
variable {Y : Type} {n k d : ℕ}

private theorem trim_factor {A : Type} [Fintype A] [Ports A] {M : Y → Bits d → A → ℂ}
    (hf : ∀ t, Free (M t)) (ok : Y → Bool) (y : Words n Y)
    (v : Ket (Words n A)) (hv : ∀ {m} {a : Bits m → Words n A}, wired a →
      Factor (fun w => v (a w))) :
    blocks d (count ok y) (trim ok y (act (parallel (fun _ => M) y) v)) := by
  let e := regroup (count ok y) d Bool
  refine ⟨permute e.symm (trim ok y (act (parallel (fun _ => M) y) v)), ?_, ?_⟩
  · apply Factor.ray
    apply Ports.sum
    intro m p a ha
    apply Factor.mul
    · have hb : wired (fun w : Bits m => e.symm (w ∘ p)) :=
        fun i j => Wire.bit (p (finProdFinEquiv (i,j)))
      exact Factor.prod _ (fun i => hf (y i) (fill_wired ok y hb i) (ha i))
    · exact hv ha
  · apply PiLp.ext; intro b; simp [permute, e]

theorem trim_free {M : Y → Bits d → Bits k → ℂ} (hf : ∀ t, Free (M t))
    (ok : Y → Bool) (y : Words n Y) (v : Q (n*k)) (hv : Ray (n*k) v) :
    blocks d (count ok y) (trim ok y (act (parallel (fun _ => M) y)
      (permute (regroup n k Bool) v))) := by
  apply trim_factor hf
  intro m a ha
  exact rayFactor hv (a := fun w => regroup n k Bool (a w))
    (fun i => ha i.divNat i.modNat)

theorem trim_free_blocks {b : ℕ} {M : Y → Bits d → Words k (Bits b) → ℂ}
    (hf : ∀ t, Free (M t)) (ok : Y → Bool) (y : Words n Y)
    (v : Ket (Words (n*k) (Bits b))) (hv : blocks b (n*k) v) :
    blocks d (count ok y) (trim ok y (act (parallel (fun _ => M) y)
      (permute (regroup n k (Bits b)) v))) := by
  obtain ⟨z,hz,rfl⟩ := hv
  apply trim_factor hf
  intro m a ha
  exact rayFactor hz (a := fun w => regroup (n*k) b Bool (regroup n k (Bits b) (a w)))
    (fun i => ha i.divNat.divNat i.divNat.modNat i.modNat)

theorem parallel_mass {A : Type} [Fintype A] (M : Y → Bits d → A → ℂ) (y : Words n Y) (v : Ket A) :
    ‖act (parallel (fun _ => M) y) (copies n v)‖^2 =
      ∏ i, ‖act (M (y i)) v‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq, copies, parallel_entry, norm_prod, ← Finset.prod_pow]
  rw [Fintype.prod_sum (fun i b => ‖act (M (y i)) v b‖^2)]

/-- Repeat a flagged trial on k blocks of b qubits, keeping exactly the successful blocks.
Only the product law and exact output formula use the distinguished input. -/
theorem Trial.block_repetitions {b : ℕ} (T : Trial (Words k (Bits b)) (Bits d))
    (x : Q b) (u : Q d)
    (hx : ‖x‖ = 1) {p : ℝ}
    (hp : (∑ y, if T.ok y then ‖act (T.M y) (copies k x)‖^2 else 0) = p)
    (hs : ∀ y, T.ok y → ∃ c : ℂ, act (T.M y) (copies k x) = c • u)
    (n : ℕ) : Nonempty (Concentration.Runs (blocks b) (blocks d) x u k n p) := by
  let R := T.refineFlags
  let L := permute (regroup n k (Bits b))
  let K (y : Words n R.Y) :=
    (trim R.ok y).comp ((act (parallel (fun _ => R.M) y)).comp L)
  have he : L (copies (n*k) x) = copies n (copies k x) :=
    regroup_copies x
  have hm (y : Words n R.Y) (v) :
      ‖K y v‖^2 = ‖act (parallel (fun _ => R.M) y) (L v)‖^2 :=
    trim_norm R.ok y R.M T.refine_miss _
  refine ⟨{
    outcomes := Fintype.card (T.Y × Bits d)
    ok := R.ok
    prob := fun y => ‖act (R.M y) (copies k x)‖^2
    total := ?_
    success := (T.refine_mass _).trans hp
    K := K
    complete := ?_
    free := ?_
    law := ?_
    out := ?_ }⟩
  · rw [R.tp.complete, copies_unit hx, one_pow]
  · intro v
    refine Eq.trans (Finset.sum_congr rfl fun y _ => hm y v) ?_
    rw [(parallel_tp (fun _ : Fin n => R.M) (fun _ => R.tp)).complete]
    exact permute_sq _ _
  · exact fun y v hv => trim_free_blocks R.free R.ok y v hv
  · intro y
    exact (hm y _).trans (by rw [he, parallel_mass])
  · intro y
    simp only [K, LinearMap.comp_apply, he]
    exact trim_output R.ok y R.M _ u (T.refine_output hs)

/-- Repeat a flagged k-to-d trial, keeping exactly the successful blocks.
Only the product law and exact output formula use the distinguished input. -/
theorem Trial.repetitions (T : Trial (Bits k) (Bits d)) (x : Q 1) (u : Q d)
    (hx : ‖single x‖ = 1) {p : ℝ}
    (hp : (∑ y, if T.ok y then ‖act (T.M y) (copies k (single x))‖^2 else 0) = p)
    (hs : ∀ y, T.ok y → ∃ c : ℂ, act (T.M y) (copies k (single x)) = c • u)
    (n : ℕ) : Nonempty (Concentration.Runs (blocks 1) (blocks d) x u k n p) := by
  let e := (singles k).symm
  let U := T.pull e (by intro n a ha i; exact ha i 0)
  have h (y : T.Y) : act (U.M y) (copies k x) = act (T.M y) (copies k (single x)) := by
    apply PiLp.ext; intro b
    rw [act_apply, act_apply, ← Equiv.sum_comp (singles k) (fun a => U.M y b a * copies k x a)]
    rfl
  have hn : ‖x‖ = 1 := by
    have hsq : ‖single x‖^2 = ‖x‖^2 := permute_sq (Equiv.funUnique (Fin 1) Bool).symm x
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hsq.symm.trans (by rw [hx]))
  apply U.block_repetitions x u hn _ _ n
  · simp_rw [h]; exact hp
  · intro y hy
    rw [h]
    exact hs y hy

end RankTransfer.Qubits.Distill
