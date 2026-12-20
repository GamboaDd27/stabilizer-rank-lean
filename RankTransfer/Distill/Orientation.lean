module

public import RankTransfer.Distill.Measurement
public import RankTransfer.ParityState

/-!
Order the two largest Bloch magnitudes by H and S gates. All coordinates
are unnormalized until after the selected measurement branch is fixed.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits.Distill
open Pauli Clifford Complex

open Parity (bloch trace_eq)

def s2 (b a : Bool) : ℂ := (if b then I else 1) * id2 b a

theorem s2_tp : IsTP (fun _ : Unit => s2) := by
  intro i j
  cases i <;> cases j <;> simp [gram, s2, id2]

theorem s2_free : Free s2 := fun {_} {_} {_} hb ha =>
  (Wire.s hb).mul (id2_free hb ha)

theorem h_apply (v : Ket Bool) (b : Bool) :
    act h2 v b = (v false + signBit true b * v true) / (Real.sqrt 2 : ℂ) := by
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  cases b <;> simp [h2, signBit] <;> field_simp <;> ring_nf <;> rw [sqrt2sq] <;> ring

theorem s_apply (v : Ket Bool) (b : Bool) :
    act s2 v b = (if b then I else 1) * v b := by simp [s2, id2]

theorem h_lift (v : Ket Bool) :
    liftOne (act h2 v) = had 0 (liftOne v) := by
  apply PiLp.ext; intro a
  change act h2 v (a 0) = H 0 (liftOne v) a
  rw [h_apply]; simp [H, liftOne]

theorem s_lift (v : Ket Bool) :
    liftOne (act s2 v) = ph 0 (liftOne v) := by
  apply PiLp.ext; intro a
  exact s_apply v (a 0)

set_option maxHeartbeats 550000 in
theorem h_bloch (v : Ket Bool) : bloch (act h2 v) =
    ⟨(bloch v).t, (bloch v).z, -(bloch v).y, (bloch v).x⟩ := by
  have hn : Real.sqrt 2 ≠ 0 := by positivity
  simp only [bloch, h_apply, Complex.sq_norm, Complex.normSq_apply]
  simp [signBit]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> norm_num [Real.sq_sqrt] <;> ring

theorem s_bloch (v : Ket Bool) : bloch (act s2 v) =
    ⟨(bloch v).t, -(bloch v).y, (bloch v).x, (bloch v).z⟩ := by
  simp only [bloch, s_apply, Complex.sq_norm, Complex.normSq_apply]
  simp
  constructor <;> first | ring1 | constructor <;> ring

abbrev gate (G : Bool → Bool → ℂ) (ht : IsTP (fun _ : Unit => G)) (hf : Free G) :
    Trial Bool Bool where
  Y := Unit
  M _ := G
  ok _ := true
  tp := ht
  free _ := hf

variable {d : ℕ} {x : Q d} {t a b z : ℝ}

/-- A distinguished output qubit and its four Bloch entries. -/
def Has (x : Q d) (t a b z : ℝ) : Prop :=
  ∃ (T : Trial (Bits d) Bool) (y : T.Y),
    let v := act (T.M y) x
    ¬ Ray 1 (liftOne v) ∧ bloch v = ⟨t,a,b,z⟩

namespace Has
theorem swap (h : Has x t a b z) : Has x t z (-b) a := by
  obtain ⟨T,y,hn,e⟩ := h
  refine ⟨T.seq (gate h2 h2_tp h2_free), (y,()), ?_⟩
  change ¬ Ray 1 (liftOne (act (mm h2 (T.M y)) x)) ∧ bloch (act (mm h2 (T.M y)) x) = _
  rw [act_mm, h_bloch, e, h_lift]
  refine ⟨fun h => hn ?_, rfl⟩
  rw [← had_twice 0 (liftOne _)]
  exact Ray.had 0 h

theorem turn (h : Has x t a b z) : Has x t (-b) a z := by
  obtain ⟨T,y,hn,e⟩ := h
  refine ⟨T.seq (gate s2 s2_tp s2_free), (y,()), ?_⟩
  change ¬ Ray 1 (liftOne (act (mm s2 (T.M y)) x)) ∧ bloch (act (mm s2 (T.M y)) x) = _
  rw [act_mm, s_bloch, e, s_lift]
  refine ⟨fun h => hn ?_, rfl⟩
  rw [← ph_four 0 (liftOne _)]
  exact Ray.s 0 (Ray.s 0 (Ray.s 0 h))

theorem signs (h : Has x t a b z) : ∃ y, y^2 = b^2 ∧ Has x t |a| y |z| := by
  have hx : ∃ y, y^2 = b^2 ∧ Has x t |a| y z := by
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]; exact ⟨_, rfl, h⟩
    · rw [abs_of_nonpos ha]; exact ⟨-b, by ring, h.turn.turn⟩
  obtain ⟨y,hy,k⟩ := hx
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]; exact ⟨_, hy, k⟩
  · rw [abs_of_nonpos hz]
    exact ⟨_, by simpa using hy, k.swap.turn.turn.swap⟩

theorem sort (h : Has x t a b z) :
    ∃ A B C, 0 ≤ C ∧ C ≤ A ∧ B^2 ≤ C^2 ∧ Has x t A B C := by
  have h₁ : ∃ i j, j^2 ≤ i^2 ∧ Has x t i j z := by
    rcases le_total (b^2) (a^2) with he | he
    · exact ⟨_,_,he,h⟩
    · exact ⟨-b,a,by simpa,h.turn⟩
  obtain ⟨i,j,hj,k⟩ := h₁
  have h₂ : ∃ l m r, m^2 ≤ l^2 ∧ m^2 ≤ r^2 ∧ Has x t l m r := by
    rcases le_total (j^2) (z^2) with he | he
    · exact ⟨_,_,_,hj,he,k⟩
    · exact ⟨- -j,z,i,by simpa,he.trans hj,k.swap.turn⟩
  obtain ⟨l,m,r,h₁,h₂,g⟩ := h₂
  obtain ⟨y,hy,hg⟩ := g.signs
  rcases le_total |r| |l| with he | he
  · exact ⟨_,_,_,abs_nonneg _,he,by simpa [hy] using h₂,hg⟩
  · exact ⟨_,_,_,abs_nonneg _,he,by simp [hy,h₁],hg.swap⟩

theorem physical (h : Has x t a b z) (hx : ‖x‖ = 1) :
    0 < t ∧ t ≤ 1 ∧ a^2 + z^2 + b^2 = t^2 ∧ a < t := by
  obtain ⟨T,y,hn,e⟩ := h
  let v := act (T.M y) x
  have ht : (bloch v).t = t := congrArg Face.W.t e
  have ha : (bloch v).x = a := congrArg Face.W.x e
  have hb : (bloch v).y = b := congrArg Face.W.y e
  have hz : (bloch v).z = z := congrArg Face.W.z e
  have hv : v ≠ 0 := by
    intro hv
    apply hn
    change Ray 1 (liftOne v)
    rw [hv]; exact zero_ray _
  have he : ‖v‖ ^ 2 = t := (trace_eq v).symm.trans ht
  have hp := T.tp.complete x
  rw [hx, one_pow] at hp
  have hle := Finset.single_le_sum (f := fun i => ‖act (T.M i) x‖^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ y)
  refine ⟨he ▸ pow_pos (norm_pos_iff.mpr hv) 2, he ▸ hp ▸ hle, ?_, ?_⟩
  · rw [← ha, ← hb, ← hz, ← ht]
    simp [bloch, Complex.sq_norm, Complex.normSq_apply]; ring
  have hne : v false - v true ≠ 0 := by
    intro heq
    apply hn
    have hf := sub_eq_zero.mp heq
    change Ray 1 (liftOne v)
    convert (Factor.const (n := 1) (v false)).ray using 1
    apply PiLp.ext; intro w
    change v (w 0) = _
    cases w 0 <;> simp [hf]
  have hs := pow_pos (norm_pos_iff.mpr hne) 2
  rw [← ha, ← ht]
  simp [bloch, Complex.sq_norm, Complex.normSq_apply] at hs ⊢
  linarith

end Has
end RankTransfer.Qubits.Distill
