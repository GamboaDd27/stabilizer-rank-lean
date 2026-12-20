module

public import RankTransfer.Distill.Orientation
public import RankTransfer.Distill.Step

/-!
Leaf preparation. The success weight is the actual mass of the selected
branch. The fair H twirl preserves it and sets the two coordinates equal.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace RankTransfer.Qubits.Distill
open Pauli Complex

open Parity (bloch)

def coin (y b a : Bool) : ℂ :=
  if y then signBit b a / 2 else (↑(Real.sqrt 2) / 2 : ℂ) * id2 b a

theorem coin_tp : IsTP coin := by
  intro i j
  cases i <;> cases j <;> simp [gram, coin, id2, signBit, map_ofNat] <;>
    ring_nf <;> norm_num [sqrt2sq]

theorem coin_free (y : Bool) : Free (coin y) := by
  intro n b a hb ha
  cases y
  · exact (Factor.const _).mul (id2_free hb ha)
  · simp only [coin, ite_true, div_eq_mul_inv]
    exact (Wire.sign hb ha).mul (.const _)

def rawAxis (t r : ℝ) (b c : Bool) : ℂ :=
  if b = c then (t + signBit b true * r)/2 else r/2

set_option maxHeartbeats 900000 in
theorem twirl (v : Ket Bool) (b c : Bool) :
    (∑ y, act (coin y) v b * conj (act (coin y) v c)) =
    rawAxis (bloch v).t (((bloch v).x + (bloch v).z)/2) b c := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  cases b <;> cases c <;> apply Complex.ext <;>
    simp [coin, id2, signBit, rawAxis, bloch, Complex.sq_norm, Complex.normSq_apply,
      div_eq_mul_inv, map_ofNat] <;> ring_nf <;> rw [hs] <;> ring

variable {d : ℕ} {x : Q d} {p a b z : ℝ}

theorem twirled (h : Has x p a z b) :
    ∃ T : Trial (Bits d) Bool, ∀ i j, T.rho x i j = rawAxis p ((a+b)/2) i j := by
  classical
  obtain ⟨T,y,_,e⟩ := h
  refine ⟨{
    Y := T.Y × Bool
    M := fun s => mm (coin s.2) (T.M s.1)
    ok := fun s => decide (s.1 = y)
    tp := mm_tp T.tp (G := fun _ => coin) (fun _ => coin_tp)
    free := fun s => (coin_free _).mm (T.free _) }, ?_⟩
  intro i j
  simp only [Trial.rho, Fintype.sum_prod_type, block, decide_eq_true_eq, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, act_mm]
  rw [twirl, e]

theorem leaf (x : Q d) (hx : ‖x‖ = 1) (w : Q 1) (path : XZPath x w) (hn : ¬ Ray 1 w) :
    ∃ a b z p : ℝ, 0 ≤ b ∧ b ≤ a ∧ z^2 ≤ b^2 ∧ a^2+b^2+z^2 = 1 ∧ a < 1 ∧
      0 < p ∧ p ≤ 1 ∧ ∃ T : Trial (Bits d) Bool, ∀ i j,
        T.rho x i j = p * axis (Real.sqrt (((a+b)/2)^2)) i j := by
  obtain ⟨T,y,c,hc,he⟩ := realize_path path
  let r := bloch (act (T.M y) x)
  have h0 : Has x r.t r.x r.y r.z := by
    refine ⟨T,y,?_,rfl⟩
    intro hr
    apply hn
    rw [he] at hr
    have h : liftOne (c • single w) = c • w := by
      change c • liftOne (single w) = _
      rw [lift_single]
    simpa only [h, inv_smul_smul₀ hc] using Ray.scale c⁻¹ hr
  obtain ⟨a,z,b,hb,hba,hz,h⟩ := h0.sort
  obtain ⟨hp,hp1,hs,ha⟩ := h.physical hx
  obtain ⟨D,hd⟩ := twirled h
  have ha0 := hb.trans hba
  refine ⟨a/r.t,b/r.t,z/r.t,r.t,by positivity, div_le_div_of_nonneg_right hba hp.le,
    ?_,?_,(div_lt_one hp).mpr ha,hp,hp1,D,?_⟩
  · rw [div_pow, div_pow]; exact div_le_div_of_nonneg_right hz (sq_nonneg _)
  · rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, hs, div_self (by positivity)]
  intro i j
  rw [hd, Real.sqrt_sq (by positivity)]
  have hpt : (r.t : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  simp only [rawAxis, axis, ofReal_div, ofReal_add, ofReal_ofNat]
  split <;> field_simp

end RankTransfer.Qubits.Distill
