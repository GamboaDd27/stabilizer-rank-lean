module

public import RankTransfer.Distill.Code

/-!
Realization of an X/Z reduction by complete measurements.
The distinguished outcome carries its amplitude, including the
normalization of every X measurement.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace RankTransfer.Qubits.Distill
open Pauli Complex

variable {n : ℕ}

def id2 (b a : Bool) : ℂ := if b = a then 1 else 0

theorem id2_tp : IsTP (fun _ : Unit => id2) := by
  intro i j; simp [gram, id2, apply_ite (conj : ℂ → ℂ), eq_comm]

theorem id2_free : Free id2 := fun {_} {_} {_} hb ha => Wire.delta hb ha

abbrev measure (n : ℕ) (W : Bool → Bool → ℂ)
    (ht : IsTP (fun _ : Unit => W)) (hf : Free W) :
    Trial (Bits (n+1)) (Bits n) where
  Y := Bool
  M y b a := W y (a 0) * if Fin.tail a = b then 1 else 0
  ok _ := true
  tp i j := by
    have e : i = j ↔ i 0 = j 0 ∧ Fin.tail i = Fin.tail j :=
      ⟨by rintro rfl; simp, fun h => by
        rw [← Fin.cons_self_tail i, h.1, h.2, Fin.cons_self_tail]⟩
    have h := ht (i 0) (j 0)
    rw [gram, Fintype.sum_unique] at h
    by_cases he : Fin.tail i = Fin.tail j
    · simpa [gram, e, he, apply_ite (conj : ℂ → ℂ)] using h
    · simp [gram, e, he, apply_ite (conj : ℂ → ℂ)]
  free y := by
    intro m b a hb ha
    exact (hf (Wire.const y) (ha 0)).mul (bitEq (a := fun w => Fin.tail (a w))
      (fun j => ha j.succ) hb)

theorem measure_apply (W : Bool → Bool → ℂ) (ht hf) (v : Q (n+1)) (y : Bool) (b : Bits n) :
    act ((measure n W ht hf).M y) v b = ∑ i, W y i * row v i b := by
  rw [act_apply, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool))
    (fun a => (measure n W ht hf).M y b a * v a), Fintype.sum_prod_type]
  simp [Fin.consEquiv, ite_mul, row]

abbrev column (n : ℕ) : Trial (Bits (n+1)) Bool where
  Y := Bits n
  M y b a := if a = Fin.cons b y then 1 else 0
  ok _ := true
  tp i j := by
    rw [gram, Finset.sum_comm, ← Fintype.sum_prod_type']
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    change (∑ p, conj (if i = e p then (1 : ℂ) else 0) * (if j = e p then 1 else 0)) = _
    rw [e.sum_comp (fun a => conj (if i = a then (1 : ℂ) else 0) * (if j = a then 1 else 0))]
    simp [apply_ite (conj : ℂ → ℂ)]
  free y := by
    intro m b a hb ha
    apply bitEq ha (b := fun w => Fin.cons (b w) y)
    intro i
    refine Fin.cases hb (fun j => ?_) i
    simp only [Fin.cons_succ]
    exact Wire.const _

def single (w : Q 1) : Ket Bool := WithLp.toLp 2 fun b => w (fun _ => b)
def liftOne (v : Ket Bool) : Q 1 := WithLp.toLp 2 fun w => v (w 0)

theorem lift_single (w : Q 1) : liftOne (single w) = w := by
  apply PiLp.ext; intro a
  exact congrArg w.ofLp (show (fun _ : Fin 1 => a 0) = a by
    funext i; rw [Subsingleton.elim i 0])

def Reaches (v : Q n) (w : Q 1) : Prop :=
  ∃ (T : Trial (Bits n) Bool) (y : T.Y) (c : ℂ), c ≠ 0 ∧
    act (T.M y) v = c • single w

private theorem follow {m} (T : Trial (Bits n) (Bits m)) (y : T.Y)
    {v : Q n} {u : Q m} {w : Q 1} {c : ℂ} (hc : c ≠ 0)
    (h : act (T.M y) v = c • u) (e : Reaches u w) : Reaches v w := by
  obtain ⟨U,z,d,hd,he⟩ := e
  refine ⟨T.seq U, (y,z), c*d, mul_ne_zero hc hd, ?_⟩
  change act (mm (U.M z) (T.M y)) v = _
  rw [act_mm, h, map_smul, he, smul_smul]

theorem realize_path {v : Q n} {w : Q 1} (p : XZPath v w) : Reaches v w := by
  have hn : (↑(Real.sqrt 2)/2 : ℂ) ≠ 0 := by
    exact div_ne_zero (ofReal_ne_zero.mpr (by positivity)) (by norm_num)
  induction p with
  | done v =>
    refine ⟨column 0, zeroWord 0, 1, one_ne_zero, ?_⟩
    rw [one_smul]
    apply PiLp.ext; intro b
    simp [act_apply, single, ite_mul]
    exact congrArg v.ofLp (by funext i; rw [show i = 0 by omega]; rfl)
  | @z m v t w _ ih =>
    apply follow (measure m id2 id2_tp id2_free) t one_ne_zero _ ih
    rw [one_smul]
    apply PiLp.ext; intro b
    rw [measure_apply]; simp [id2]
  | @plus m v w _ ih =>
    apply follow (measure m h2 h2_tp h2_free) false hn _ ih
    apply PiLp.ext; intro b
    rw [measure_apply]; simp [h2, signBit]; ring
  | @minus m v w _ ih =>
    apply follow (measure m h2 h2_tp h2_free) true hn _ ih
    apply PiLp.ext; intro b
    rw [measure_apply]; simp [h2, signBit]; ring
  | @column m v z =>
    refine ⟨column m, z, 1, one_ne_zero, ?_⟩
    rw [one_smul]
    apply PiLp.ext; intro b
    cases b <;> simp [single, qubit, row, ite_mul]

end RankTransfer.Qubits.Distill
