module

public import RankTransfer.ParityTrial
public import RankTransfer.Flagged

/-!
Independent repetition with a variable number of surviving qubits. Each
trial routes a success behind the unprocessed inputs. The induction tracks
the scalar on the true input, while completeness and freeness hold globally.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits.Parity
open Pauli Flagged
variable {m n k : ℕ} {f u : Ket Bool} {s : ℝ}

theorem wires_copies (e : Fin n ≃ Fin m) (v : Ket Bool) :
    wires e (copies n v) = copies m v := wires_tensor e (fun _ => v)

theorem get_total (T : Trial k f u s) (hf : ‖f‖ = 1) (hu : ‖u‖ = 1) :
    (∑ i, ‖T.coeff i‖ ^ 2) = 1 := by
  let v := load f (fun _ : Fin 0 => u) 0
  have h := (T.run 0 0).complete (tensor (load f v k))
  have hv : v = fun _ => f := by funext i; exact Fin.elim0 i
  have he : ‖tensor (load f v k)‖ = 1 := by
    rw [hv, load_const]
    exact copies_unit hf _
  rw [he, one_pow] at h
  have ht (i) : ‖(T.run 0 0).K i (tensor (load f v k))‖ ^ 2 = ‖T.coeff i‖ ^ 2 := by
    unfold v
    rw [T.track, norm_smul]
    change (‖T.coeff i‖ * ‖copies _ u‖) ^ 2 = _
    rw [copies_unit hu, mul_one]
  simp_rw [ht] at h
  exact h

variable {Y : Type}

theorem count_succ (ok : Y → Bool) (y : Words (n+1) Y) :
    count ok y = bit (ok (y 0)) + count ok (Fin.tail y) := by
  unfold count
  rw [Fin.sum_univ_succ]
  rfl

theorem batch (T : Trial k f u s) (n m : ℕ) :
    ∃ D : StabilizerInstrument (m+n*k)
        (fun y : Words n (Fin T.outcomes) => m + count T.ok y),
      ∀ y, D.K y (stack f u m (n*k)) =
        (∏ i, T.coeff (y i)) • copies (m + count T.ok y) u := by
  induction n generalizing m with
  | zero =>
    have hz (y : Words 0 (Fin T.outcomes)) : m + 0*k = m + count T.ok y := by
      simp [count]
    refine ⟨{
      K := fun y => wires (finCongr (hz y))
      complete := fun v => by simp [wires_sq, Words]
      free := fun y v h => h.wires _ }, ?_⟩
    intro y
    have he : stack f u m (0*k) = copies (m+0*k) u := by rw [Nat.zero_mul]; rfl
    change wires (finCongr (hz y)) _ = _
    rw [he, wires_copies]
    simp
  | succ n ih =>
    choose R hr using ih
    let b := fun i => m + bit (T.ok i)
    let A := T.run m (n*k)
    obtain ⟨e, he⟩ := load_add m (n*k) k
    let p := (finCongr (congrArg (m + ·) (Nat.succ_mul n k))).trans e
    have hp : wires p (stack f u m ((n+1)*k)) =
        tensor (load f (load f (fun _ : Fin m => u) (n*k)) k) := by
      have tr (a : ℕ) (h : a = n*k+k) :
          wires ((finCongr (congrArg (m + ·) h)).trans e) (stack f u m a) =
            tensor (load f (load f (fun _ : Fin m => u) (n*k)) k) := by
        subst a
        change wires e (tensor _) = _
        rw [wires_tensor, he]
      exact tr _ (Nat.succ_mul n k)
    have hw (y : Words (n+1) (Fin T.outcomes)) :
        b (y 0) + count T.ok (Fin.tail y) = m + count T.ok y := by
      rw [count_succ, ← Nat.add_assoc]
    let K := fun y : Words (n+1) (Fin T.outcomes) =>
      (wires (finCongr (hw y))).comp
        (((R (b (y 0))).K (Fin.tail y)).comp ((A.K (y 0)).comp (wires p)))
    refine ⟨⟨K, ?_, ?_⟩, ?_⟩
    · intro v
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin T.outcomes))
        (fun y => ‖K y v‖^2), Fintype.sum_prod_type]
      have hk (y : Words (n+1) (Fin T.outcomes)) : ‖K y v‖ ^ 2 =
          ‖(R (b (y 0))).K (Fin.tail y) (A.K (y 0) (wires p v))‖ ^ 2 :=
        wires_sq (finCongr (hw y)) _
      refine Eq.trans ?_ ((A.complete (wires p v)).trans (wires_sq p v))
      refine Finset.sum_congr rfl fun i _ => Eq.trans ?_ ((R (b i)).complete (A.K i (wires p v)))
      refine Finset.sum_congr rfl fun z _ => (hk (Fin.cons i z)).trans ?_
      rfl
    · intro y v h
      exact ((R (b (y 0))).free (Fin.tail y) _ (A.free (y 0) _ (h.wires p))).wires _
    · intro y
      change wires (finCongr (hw y)) ((R (b (y 0))).K (Fin.tail y)
        ((T.run m (n*k)).K (y 0) (wires p (stack f u m ((n+1)*k))))) = _
      rw [hp, T.track, map_smul, hr, map_smul, map_smul, wires_copies, smul_smul,
        Fin.prod_univ_succ (fun i => T.coeff (y i))]
      rfl

/-- No previously stored qubits at the start of a batch. -/
theorem repeat_trial (T : Trial k f u s) (n : ℕ) :
    ∃ D : StabilizerInstrument (n*k) (count (n := n) T.ok),
      ∀ y, D.K y (copies (n*k) f) = (∏ i, T.coeff (y i)) • copies (count T.ok y) u := by
  obtain ⟨A, ha⟩ := batch T n 0
  let e := finCongr (Nat.zero_add (n*k)).symm
  let g := fun y : Words n (Fin T.outcomes) => finCongr (Nat.zero_add (count T.ok y))
  have he : wires e (copies (n*k) f) = stack f u 0 (n*k) := by
    rw [wires_copies, stack, show (fun _ : Fin 0 => u) = fun _ => f by funext i; exact Fin.elim0 i,
      load_const]
    rfl
  refine ⟨{
    K := fun y => (wires (g y)).comp ((A.K y).comp (wires e))
    complete := fun v => by simp only [LinearMap.comp_apply, wires_sq, A.complete]
    free := fun y v h => (A.free y _ (h.wires e)).wires _ }, ?_⟩
  intro y
  change wires (g y) (A.K y (wires e (copies _ f))) = _
  rw [he, ha, map_smul, wires_copies]

end RankTransfer.Qubits.Parity
