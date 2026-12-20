module

public import RankTransfer.Distill.Retry
public import RankTransfer.Distill.Measurement

/-!
Rotate the Hadamard direction onto T by S H S (up to global phase,
H S† H), then express amplitudes in the translated T basis.
Only the physical rotation needs to preserve stabilizers.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace RankTransfer.Qubits.Distill
open Complex Steane

def rot (b a : Bool) : ℂ :=
  (if b then I else 1) * h2 b a * (if a then I else 1)

theorem rot_free : Free rot := fun {_} {_} {_} hb ha =>
  ((Wire.s hb).mul (h2_free hb ha)).mul (Wire.s ha)

def out := mm (fun b a => conj (tmat () a b)) rot

theorem out_tp : IsTP (fun _ : Unit => out) := by
  intro i j
  cases i <;> cases j <;>
    simp [gram, out, mm, tmat, rot, h2, signBit, map_ofNat] <;>
    ring_nf <;> simp [sqrt2sq, I_sq, show (Real.sqrt 2 : ℂ)^4 = 4 by
      rw [show (4:ℕ) = 2*2 by decide, pow_mul, sqrt2sq]; norm_num] <;> ring

theorem out_rot (b a : Bool) : mm (tmat ()) out b a = rot b a := by
  cases b <;> cases a <;>
    simp [out, mm, tmat, rot, h2, signBit, map_ofNat] <;>
    ring_nf <;> simp [I_sq, show (Real.sqrt 2 : ℂ)^3 = 2 * (Real.sqrt 2 : ℂ) by
      rw [show (3:ℕ) = 2+1 by decide, pow_succ, sqrt2sq]] <;> ring

theorem out_good (p s : ℝ) :
    evolve out (fun b c => ↑p * axis s b c) false false =
      ↑(p * ((1 + Real.sqrt 2 * s)/2)) := by
  simp [evolve, out, mm, rot, tmat, h2, axis, signBit, map_ofNat]
  ring_nf
  simp [I_sq, sqrt2sq, show (Real.sqrt 2 : ℂ)^3 = 2 * (Real.sqrt 2 : ℂ) by
    rw [show (3:ℕ) = 2+1 by decide, pow_succ, sqrt2sq],
    show (Real.sqrt 2 : ℂ)^4 = 4 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sqrt2sq]; norm_num]
  ring

variable {A : Type} [Fintype A] [DecidableEq A] [Ports A] (T : Trial A Bool)

/-- On failure measure the remaining qubit and return |0⟩. On success
the extra transcript bit is fixed to false and the rotation is applied. -/
def finish (ok c b a : Bool) : ℂ :=
  if ok then (if c then 0 else out b a)
  else (Real.sqrt 2 : ℂ)/2 * id2 c a

theorem finish_tp (ok : Bool) : IsTP (finish ok) := by
  intro i j
  cases ok
  · cases i <;> cases j <;> simp [gram, finish, id2, map_ofNat] <;>
      ring_nf <;> norm_num [sqrt2sq]
  · simpa [gram, finish] using out_tp i j

theorem finish_free (ok c : Bool) : Free (mm (tmat ()) (finish ok c)) := by
  cases ok
  · have e : mm (tmat ()) (finish false c) = fun b a => id2 b false * id2 c a := by
      funext b a
      cases b <;> simp [mm, tmat, finish, signBit, id2]
      ring_nf
      norm_num [sqrt2sq]
    rw [e]
    intro n b a hb ha
    exact (id2_free hb (Wire.const false)).mul (id2_free (Wire.const c) ha)
  cases c
  · change Free (mm (tmat ()) out)
    rw [show mm (tmat ()) out = rot from funext fun b => funext (out_rot b)]
    exact rot_free
  · intro n b a _ _
    simp only [mm, finish, ite_true, mul_zero, Finset.sum_const_zero]
    exact Factor.const 0

def output (y : T.Y × Bool) := mm (finish (T.ok y.1) y.2) (T.M y.1)

theorem output_tp : IsTP (output T) :=
  mm_tp T.tp (G := fun y => finish (T.ok y)) (fun _ => finish_tp _)

theorem output_free (y : T.Y × Bool) : Free (mm (tmat ()) (output T y)) := by
  have e : mm (tmat ()) (output T y) = mm (mm (tmat ()) (finish (T.ok y.1) y.2)) (T.M y.1) := by
    funext b a
    simp only [output, mm, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [e]
  exact (finish_free _ _).mm (T.free _)

theorem weight (x : Ket A) (b : Bool) :
    evolve out (T.rho x) b b =
      ↑(∑ y, if T.ok y then ‖act (mm out (T.M y)) x b‖^2 else (0 : ℝ)) := by
  simp only [evolve, Trial.rho, Finset.mul_sum]
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm, ofReal_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [act_mm, apply_ite Complex.ofReal, ← Trial.sq]
  cases T.ok y
  · simp [block]
  simp only [block, ite_true, act_apply out, map_sum, map_mul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem error (x : Ket A) (hx : ‖x‖ = 1) (f u : ℝ) (hf : 0 ≤ f)
    (hu' : u ≤ 1/2)
    (h : ∀ b c, T.rho x b c = ↑(1-f) * axis (Real.sqrt u) b c) :
    prob (output T) x true ≤ err u + f := by
  have he := weight T x false
  rw [show T.rho x = _ from funext fun b => funext (h b), out_good] at he
  have hle : (1-f) * ((1 + Real.sqrt 2 * Real.sqrt u)/2) ≤ prob (output T) x false := by
    rw [ofReal_injective he, prob, Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro y _
    refine le_trans ?_ (Finset.single_le_sum (f := fun c => ‖act (output T (y,c)) x false‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ false))
    cases h : T.ok y <;> simp [output, h, show finish true false = out by rfl]
  have ht := prob_total (output_tp T) hx
  rw [Fintype.sum_bool] at ht
  have hs : Real.sqrt (2*u) ≤ 1 := by
    rw [Real.sqrt_le_iff]; constructor <;> linarith
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hle
  unfold err
  nlinarith [mul_nonneg hf (sub_nonneg.mpr hs)]

end RankTransfer.Qubits.Distill
