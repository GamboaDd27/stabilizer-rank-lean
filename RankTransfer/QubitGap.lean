module

public import RankTransfer.Distill.Orientation
public import RankTransfer.NormalForm

/-!
For a pure qubit the best squared stabilizer overlap is half of one
plus the largest absolute Bloch coordinate. Clifford gates permute
the three absolute coordinates.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace RankTransfer.Products
open Pauli Qubits Qubits.Clifford Qubits.Distill Qubits.Parity

def peak (v : Ket Bool) : ℝ :=
  max |(bloch v).x| (max |(bloch v).y| |(bloch v).z|)

private theorem trace_one (v : Q 1) (h : ‖v‖ = 1) :
    ‖single v false‖ ^ 2 + ‖single v true‖ ^ 2 = 1 := by
  have he : ‖single v‖^2 = ‖v‖^2 := permute_sq (Equiv.funUnique (Fin 1) Bool).symm v
  change (bloch (single v)).t = _
  rw [trace_eq, he, h, one_pow]

private theorem single_had (v : Q 1) : single (had 0 v) = act h2 (single v) := by
  have he := h_lift (single v)
  rw [lift_single] at he
  rw [← he]; rfl

private theorem single_phase (v : Q 1) : single (ph 0 v) = act s2 (single v) := by
  have he := s_lift (single v)
  rw [lift_single] at he
  rw [← he]; rfl

private def Bound (v : Q 1) : Prop :=
  ∀ x : Q 1, ‖x‖ = 1 →
    2 * ‖⟪v, x⟫_ℂ‖ ^ 2 ≤ ‖v‖^2 * (1 + peak (single x))

private theorem Bound.gate {v : Q 1} {g : Q 1 →ₗ[ℂ] Q 1} (h : Bound v)
    (hg : Gate g) (e : ∀ x, peak (single (g x)) = peak (single x)) : Bound (g v) := by
  intro x hx
  obtain ⟨y, rfl⟩ := hg.unitary.surjective x
  have hi : ⟪g v, g y⟫_ℂ = ⟪v, y⟫_ℂ := hg.unitary.inner_map_map v y
  change 2 * ‖⟪g v, g y⟫_ℂ‖ ^ 2 ≤ ‖g v‖^2 * (1 + peak (single (g y)))
  rw [hi, hg.norm, e]
  exact h y ((hg.unitary.norm_map y).symm.trans hx)

private theorem Bound.phase {v : Q 1} (h : Bound v) : Bound (ph 0 v) := by
  apply h.gate (.s 0)
  intro x
  simp [peak, single_phase, s_bloch, max_left_comm]

private theorem ray_bound {s : Q 1} (hs : Ray 1 s) : Bound s := by
  induction hs with
  | basis i =>
    intro x hx
    rw [EuclideanSpace.basisFun_inner, (EuclideanSpace.basisFun _ ℂ).norm_eq_one, one_pow, one_mul]
    have ht := trace_one x hx
    have hz : |(bloch (single x)).z| ≤ peak (single x) :=
      (le_max_right _ _).trans (le_max_right _ _)
    change |‖single x false‖^2 - ‖single x true‖^2| ≤ _ at hz
    have he : x i = single x (i 0) := by
      apply congrArg x.ofLp
      funext j; rw [Subsingleton.elim j 0]
    rw [he]
    cases i 0 <;> linarith [(abs_le.mp hz).1, (abs_le.mp hz).2]
  | scale c _ ih =>
    intro x hx
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, norm_smul, mul_pow, mul_pow]
    linarith only [mul_le_mul_of_nonneg_left (ih x hx) (sq_nonneg ‖c‖)]
  | had i _ ih =>
    rw [Subsingleton.elim i 0]
    apply ih.gate (.h 0)
    intro x
    simp [peak, single_had, h_bloch, max_comm, max_left_comm]
  | s i _ ih => rw [Subsingleton.elim i 0]; exact ih.phase
  | cnot he _ _ => exact (he (Subsingleton.elim _ _)).elim
  | @mask v a _ ih =>
    have he : zmask a v = if a 0 then ph 0 (ph 0 v) else v := by
      apply PiLp.ext; intro w
      cases e : a 0 <;> cases h : w 0 <;>
        simp [zmask, ph, Qubits.phase, signBit, e, h, ← mul_assoc, Complex.I_mul_I]
    rw [he]
    split
    · exact ih.phase.phase
    · exact ih

local instance : Nonempty (UnitRay 1) :=
  ⟨⟨_, Ray.basis (zeroWord _), (EuclideanSpace.basisFun _ ℂ).norm_eq_one _⟩⟩

private theorem gap_gate {g : Q 1 →ₗ[ℂ] Q 1} (hg : Gate g)
    {v : Q 1} (hv : ‖v‖ = 1) : gap v ≤ gap (g v) := by
  suffices (⨆ s : UnitRay 1, ‖⟪s.val, g v⟫_ℂ‖ ^ 2) ≤ 1 - gap v by
    change gap v ≤ 1 - _
    linarith
  apply ciSup_le
  rintro ⟨x,hx,hn⟩
  obtain ⟨y,rfl⟩ := hg.unitary.surjective x
  let h : UnitRay 1 := ⟨y, (hg.preserves.ray y).mpr hx, (hg.norm y).symm.trans hn⟩
  change ‖⟪hg.unitary y, hg.unitary v⟫_ℂ‖ ^ 2 ≤ _
  rw [hg.unitary.inner_map_map]
  exact le_sub_comm.mp (gap_le hv h)

private theorem gap_z {x : Q 1} (hx : ‖x‖ = 1) :
    |(bloch (single x)).z| ≤ 1 - 2 * gap x := by
  have hb (b : Bool) : gap x ≤ 1 - ‖single x b‖^2 := by
    let i : Bits 1 := fun _ => b
    have he := gap_le hx ⟨_, Ray.basis i, (EuclideanSpace.basisFun _ ℂ).norm_eq_one _⟩
    rw [EuclideanSpace.basisFun_inner] at he
    exact he
  change |‖single x false‖^2 - ‖single x true‖^2| ≤ _
  rw [abs_le]
  constructor <;> linarith [hb false, hb true, trace_one x hx]

theorem qubit_gap {x : Q 1} (hx : ‖x‖ = 1) :
    gap x = (1 - peak (single x)) / 2 := by
  have h : ∀ v : Q 1, ‖v‖ = 1 → |(bloch (single v)).x| ≤ 1 - 2 * gap v := by
    intro v hv
    have he := gap_z (((Gate.h 0).norm v).trans hv)
    rw [single_had, h_bloch] at he
    exact he.trans (by linarith [gap_gate (.h 0) hv])
  have hy := h _ (((Gate.s 0).norm x).trans hx)
  rw [single_phase, s_bloch] at hy
  simp only [abs_neg] at hy
  have hp : peak (single x) ≤ 1 - 2 * gap x :=
    max_le (h x hx) (max_le (hy.trans (by linarith [gap_gate (.s 0) hx])) (gap_z hx))
  apply le_antisymm (by linarith)
  have hu : (⨆ s : UnitRay 1, ‖⟪s.val, x⟫_ℂ‖^2) ≤ (1 + peak (single x))/2 := by
    apply ciSup_le
    intro s
    have he := ray_bound s.property.1 x hx
    rw [s.property.2, one_pow, one_mul] at he
    linarith
  unfold gap
  linarith

end RankTransfer.Products
