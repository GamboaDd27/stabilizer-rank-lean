module

public import RankTransfer.Selection

/-!
A finite family of open neighborhoods handles all bounded-size pure states
with a specified separation from the stabilizer rays. Within a neighborhood
a single finite instrument works even when its inputs are different.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace RankTransfer.Products
open Qubits Pauli Steane Real
variable {d m b : ℕ} {g a : ℝ}

abbrev UnitRay (d : ℕ) := {s : Q d // Ray d s ∧ ‖s‖ = 1}

def gap (x : Q d) : ℝ := 1 - ⨆ s : UnitRay d, ‖⟪s.val, x⟫_ℂ‖ ^ 2

private def basisRay (d : ℕ) : UnitRay d :=
  ⟨_, Ray.basis (zeroWord d), (EuclideanSpace.basisFun (Bits d) ℂ).norm_eq_one _⟩

private theorem overlap_le {x : Q d} (hx : ‖x‖ = 1) (s : UnitRay d) :
    ‖⟪s.val, x⟫_ℂ‖ ^ 2 ≤ 1 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) s.val x
  rw [s.property.2, hx, mul_one] at h
  simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h

theorem gap_le {x : Q d} (hx : ‖x‖ = 1) (s : UnitRay d) :
    gap x ≤ 1 - ‖⟪s.val, x⟫_ℂ‖ ^ 2 := by
  unfold gap
  apply sub_le_sub_left
  apply le_ciSup _ s
  exact ⟨1, by rintro _ ⟨u, rfl⟩; exact overlap_le hx u⟩

theorem gap_bounds {x : Q d} (hx : ‖x‖ = 1) : 0 ≤ gap x ∧ gap x ≤ 1 := by
  let _ : Nonempty (UnitRay d) := ⟨basisRay d⟩
  exact ⟨sub_nonneg.mpr (ciSup_le (overlap_le hx)),
    (gap_le hx (basisRay d)).trans (sub_le_self _ (sq_nonneg _))⟩

/-- Above a threshold the states lie in this compact set, defined directly
by inequalities indexed by rays. Finiteness of the ray set is unnecessary. -/
def separated (d : ℕ) (a : ℝ) : Set (Q d) :=
  Metric.sphere (0 : Q d) 1 ∩
    ⋂ s : UnitRay d, {x : Q d | ‖⟪s.val,x⟫_ℂ‖ ^ 2 ≤ 1 - a}

theorem separated_compact (d : ℕ) (a : ℝ) : IsCompact (separated d a) := by
  apply (isCompact_sphere _ _).inter_right
  apply isClosed_iInter
  intro s
  exact isClosed_le ((continuous_const.inner continuous_id).norm.pow 2) continuous_const

theorem separated_mem {x : Q d} (hx : ‖x‖ = 1) (h : a ≤ gap x) :
    x ∈ separated d a := by
  refine ⟨by simpa [Metric.mem_sphere] using hx, Set.mem_iInter.mpr fun s => ?_⟩
  change ‖⟪s.val,x⟫_ℂ‖ ^ 2 ≤ 1 - a
  linarith [gap_le hx s]

theorem separated_magic {x : Q d} (ha : 0 < a) (hx : x ∈ separated d a) :
    ‖x‖ = 1 ∧ ¬Ray d x := by
  have hu : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx.1
  refine ⟨hu, fun hr => ?_⟩
  have h : ‖⟪x,x⟫_ℂ‖ ^ 2 ≤ 1 - a := Set.mem_iInter.mp hx.2 ⟨x,hr,hu⟩
  rw [inner_self_eq_norm_sq_to_K, hu] at h
  norm_num at h
  linarith

structure LocalTest (d : ℕ) (g : ℝ) where
  region : Set (Q d)
  isOpen : IsOpen region
  size : ℕ
  pos : 0 < size
  outcomes : ℕ
  mat : Fin outcomes → Bool → Words size (Bits d) → ℂ
  tp : IsTP mat
  free : ∀ k, ParallelFree (fun _ : Fin k => mat) (grouped (blocks d) k size) (tRays k)
  err : ∀ u : Fin size → Q d, (∀ i, u i ∈ region) → prob mat (tensor u) true ≤ tolerance g

theorem continuous_error {Y : Type} [Fintype Y] (M : Y → Bool → Words b (Bits d) → ℂ) :
    Continuous (fun u : Fin b → Q d => prob M (tensor u) true) := by
  have ht : Continuous (tensor (k := b) (A := Bits d)) := by
    unfold tensor
    apply (PiLp.continuous_toLp 2 _).comp
    refine continuous_pi fun w => continuous_finsetProd _ fun i _ => ?_
    exact (PiLp.continuous_apply 2 _ (w i)).comp (continuous_apply i)
  exact continuous_finsetSum _ fun y _ =>
    ((PiLp.continuous_apply 2 _ true).comp
      ((act (M y)).continuous_of_finiteDimensional.comp ht)).norm.pow 2

theorem local_test (hd : 0 < d) (laws : Laws Ray) (realize : SteaneImplementation d)
    (hg : 0 < g) {x : Q d} (hx : ‖x‖ = 1) (hns : ¬ Ray d x) :
    ∃ P : LocalTest d g, x ∈ P.region := by
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨w, path, hw, hwR⟩ := Pauli.reduce laws d x hns
    obtain ⟨a, b, z, p, hb, hba, hz, hu, ha, hp, hp1, factory⟩ :=
      realize x hx w path hw hwR
    have he : 0 < 1 - a := by linarith
    obtain ⟨hl, hmid, hh⟩ := uniform_gap he (show a ≤ 1 - (1 - a) by linarith) hb hba hz hu
    have htol : 0 < tolerance g := pow_pos
      (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by positivity))) 2
    obtain ⟨n, r, hr, herr⟩ := finite_with_leaves (hl.trans_le hmid) hh hp hp1 htol
    obtain ⟨Y, M, tp, free, bound⟩ := factory n r hr
    let B := r * 7^n
    let U := {u : Fin B → Q (d+1) | prob M (tensor u) true < tolerance g}
    have hop : IsOpen U := isOpen_lt (continuous_error M) continuous_const
    have hm : (fun _ : Fin B => x) ∈ U := lt_of_le_of_lt bound herr
    obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (hop.mem_nhds hm)
    refine ⟨⟨Metric.ball x ε, Metric.isOpen_ball, B, by unfold B; positivity,
      Y, M, tp, free, ?_⟩, Metric.mem_ball_self hε⟩
    intro u hv
    have hmem : u ∈ U := hs (Metric.mem_ball.mpr ((dist_pi_lt_iff hε).mpr hv))
    exact le_of_lt hmem

theorem finite_cover (hd : 0 < d) (laws : Laws Ray) (realize : SteaneImplementation d)
    (hg : 0 < g) (ha : 0 < a) : ∃ C : Finset (LocalTest d g),
      ∀ x : Q d, ‖x‖ = 1 → a ≤ gap x → ∃ P ∈ C, x ∈ P.region := by
  have cover : separated d a ⊆ ⋃ P : LocalTest d g, P.region := by
    intro x hx
    obtain ⟨hu, hn⟩ := separated_magic ha hx
    exact Set.mem_iUnion.mpr (local_test hd laws realize hg hu hn)
  obtain ⟨C,hC⟩ := (separated_compact d a).elim_finite_subcover
    (fun P : LocalTest d g => P.region) (fun P => P.isOpen) cover
  refine ⟨C, fun x hx h => ?_⟩
  obtain ⟨P,hP⟩ := Set.mem_iUnion.mp (hC (separated_mem hx h))
  obtain ⟨hp, hmem⟩ := Set.mem_iUnion.mp hP
  exact ⟨P, hp, hmem⟩

end RankTransfer.Products
