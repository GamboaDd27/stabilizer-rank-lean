module

public import RankTransfer.Neighborhoods

/-!
A finite cover and positive average gap force linearly many usable groups.
The rate is uniform in δ. The true input is a product; the approximant is
arbitrary and may use stabilizers entangled across all blocks.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Products
open Qubits Pauli Real
variable {d m : ℕ} {g a δ : ℝ}

abbrev Rows (d : ℕ) := ∀ m : ℕ, Fin m → Q d

def PositiveGap (u : Rows d) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, a * (m : ℝ) ≤ ∑ i, gap (u m i)

def rankAt (u : Rows d) (m : ℕ) (δ : ℝ) : ℝ :=
  chi (blocks d m) δ (tensor (u m))

def UniformGrowth (u : Rows d) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
    (1 - δ^2) * (2 : ℝ) ^ (c * m) ≤ rankAt u m δ

def Exponential (u : Rows d) (δ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, (2 : ℝ) ^ (c * m) ≤ rankAt u m δ

open Classical in
def hits (P : LocalTest d g) (u : Fin m → Q d) :=
  Finset.univ.filter (fun i => u i ∈ P.region)

theorem hit_sum (C : Finset (LocalTest d g)) (ha : 0 < a)
    (hC : ∀ x : Q d, ‖x‖ = 1 → a/2 ≤ gap x → ∃ P ∈ C, x ∈ P.region)
    (u : Fin m → Q d) (hu : ∀ i, ‖u i‖ = 1)
    (hs : a * m ≤ ∑ i, gap (u i)) :
    a*m/2 ≤ ∑ P ∈ C, ((hits P u).card : ℝ) := by
  classical
  have hi (i : Fin m) : gap (u i) ≤
      a/2 + ∑ P ∈ C, (if u i ∈ P.region then (1 : ℝ) else 0) := by
    by_cases h : a/2 ≤ gap (u i)
    · obtain ⟨P,hP,hm⟩ := hC _ (hu i) h
      have he := Finset.single_le_sum
        (f := fun P : LocalTest d g => if u i ∈ P.region then (1 : ℝ) else 0)
        (s := C) (fun _ _ => by split <;> norm_num) hP
      rw [ite_eq_left hm] at he
      linarith [(gap_bounds (hu i)).2]
    · have hh : 0 ≤ ∑ P ∈ C, (if u i ∈ P.region then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => by split <;> norm_num
      linarith
  have ht := hs.trans (Finset.sum_le_sum (fun i _ => hi i))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_comm] at ht
  simp_rw [Finset.sum_boole] at ht
  unfold hits
  linarith

theorem many_groups (C : Finset (LocalTest d g)) (ha : 0 < a)
    (hC : ∀ x : Q d, ‖x‖ = 1 → a/2 ≤ gap x → ∃ P ∈ C, x ∈ P.region) :
    ∃ f : ℝ, 0 < f ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ u : Fin m → Q d,
      (∀ i, ‖u i‖ = 1) → a*m ≤ ∑ i, gap (u i) →
      ∃ P ∈ C, ∃ k : ℕ, f*m ≤ k ∧ k * P.size ≤ (hits P u).card := by
  let L := ∑ P ∈ C, (P.size : ℝ)
  have hl : 0 ≤ L := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  let f := a / (4*(L+1))
  have hf : 0 < f := by unfold f; positivity
  obtain ⟨n,hn⟩ := exists_nat_ge (1/f)
  refine ⟨f, hf, n, fun m hm u hu hs => ?_⟩
  have hone : 1 ≤ f * m := by
    rw [mul_comm]
    exact (div_le_iff₀ hf).mp (hn.trans (Nat.cast_le.mpr hm))
  have heq : 4*f*(L+1) = a := by unfold f; field_simp
  have hstrict : (∑ P ∈ C, 2*(f*m)*(P.size : ℝ)) < ∑ P ∈ C, ((hits P u).card : ℝ) := by
    rw [← Finset.mul_sum]
    apply lt_of_lt_of_le _ (hit_sum C ha hC u hu hs)
    change 2*(f*m)*L < _
    rw [← heq]
    linarith
  obtain ⟨P,hP,hp⟩ := Finset.exists_lt_of_sum_lt hstrict
  let t := (hits P u).card
  let k := t / P.size
  refine ⟨P,hP,k,?_,Nat.div_mul_le_self _ _⟩
  have ht : t < (k+1)*P.size := by
    have hm' := Nat.mod_lt t P.pos
    have hd := Nat.div_add_mod t P.size
    rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one]
    unfold k
    omega
  have ht' : (t : ℝ) < (k+1 : ℝ)*P.size := by exact_mod_cast ht
  have hb : (0 : ℝ) < P.size := by exact_mod_cast P.pos
  have hw := (mul_lt_mul_iff_left₀ hb).mp (hp.trans ht')
  linarith

/-- At a fixed mean gap the exponent and threshold work simultaneously for
all normalized rows. The row need not be chosen before the constants. -/
theorem uniform_for_gap (hd : 0 < d) (laws : Laws Ray)
    (drop : RestrictionClosed (blocks d)) (realize : SteaneImplementation d)
    (hard : THard) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∃ n : ℕ, ∀ m ≥ n, ∀ u : Fin m → Q d,
      (∀ i, ‖u i‖ = 1) → a*m ≤ ∑ i, gap (u i) →
      ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
        (1 - δ^2) * (2 : ℝ) ^ (c*m) ≤ (chi (blocks d m) δ (tensor u) : ℝ) := by
  classical
  obtain ⟨g,hg,k₀,hk₀⟩ := hard
  obtain ⟨C,hC⟩ := finite_cover hd laws realize hg (show 0 < a/2 by positivity)
  obtain ⟨f,hf,n₁,hcount⟩ := many_groups C ha hC
  let c := g*f/4
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨n₂,hn₂⟩ := eventually_five hc
  obtain ⟨n₃,hn₃⟩ := exists_nat_ge ((k₀ : ℝ)/f)
  refine ⟨c,hc,max n₁ (max n₂ n₃),?_⟩
  intro m hm u hu hgap δ hdδ hlt
  simp only [max_le_iff] at hm
  obtain ⟨P,_,k,hk,hlen⟩ := hcount m hm.1 u hu hgap
  have hkk : k₀ ≤ k := by
    have hh := (div_le_iff₀ hf).mp (hn₃.trans (Nat.cast_le.mpr hm.2.2))
    rw [mul_comm] at hh
    exact_mod_cast hh.trans hk
  let r := chi (blocks d m) δ (tensor u)
  have ha' : Approx (blocks d m) r δ (tensor u) := chi_attained (blocks_basis d) hdδ _
  obtain ⟨x,hx,hh⟩ := pack hu drop ha' (hits P u) hlen
  have hu' (i : Fin k) (j : Fin P.size) : ‖x i j‖ = 1 := by
    obtain ⟨a,_,e⟩ := hx i j
    rw [e, hu]
  have hmem (i : Fin k) (j : Fin P.size) : x i j ∈ P.region := by
    obtain ⟨a,ha,e⟩ := hx i j
    rw [e]
    exact (Finset.mem_filter.mp ha).2
  have hbound := blocks_from_half hg (hk₀ k hkk) (fun _ => P.tp)
    (fun i => tensor_unit (hu' i)) (fun i => P.err (x i) (hmem i)) (P.free k) hh
  have he' : c*m + c*m ≤ g/2 * k := by
    unfold c
    linarith [mul_le_mul_of_nonneg_left hk hg.le]
  have hnon : 0 ≤ 1 - δ ^ 2 := by nlinarith
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 5 by norm_num)
  calc
    _ ≤ (2:ℝ) ^ (c*m) * ((1-δ^2) * 2 ^ (c*m)) :=
      mul_le_mul_of_nonneg_right (hn₂ m hm.2.1) (by positivity)
    _ = (1-δ^2) * 2 ^ (c*m + c*m) := by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he') hnon).trans hbound

theorem positive_to_uniform (hd : 0 < d) (laws : Laws Ray)
    (drop : RestrictionClosed (blocks d)) (realize : SteaneImplementation d)
    (hard : THard) (u : Rows d) (hu : ∀ m i, ‖u m i‖ = 1)
    (pos : PositiveGap u) : UniformGrowth u := by
  obtain ⟨a,ha,n₀,hgap⟩ := pos
  obtain ⟨c,hc,n,hr⟩ := uniform_for_gap hd laws drop realize hard ha
  refine ⟨c,hc,max n₀ n,fun m hm => ?_⟩
  obtain ⟨hm₀,hm'⟩ := max_le_iff.mp hm
  exact hr m hm' (u m) (hu m) (hgap m hm₀)

theorem uniform_to_exponential {u : Rows d} (h : UniformGrowth u)
    (hd : 0 ≤ δ) (hl : δ < 1) : Exponential u δ := by
  obtain ⟨c,hc,n,hn⟩ := h
  have hp : 0 < 1 - δ^2 := by nlinarith
  have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have H : 0 < Real.log 2 * (c/2) := by positivity
  obtain ⟨j,hj⟩ := exists_nat_ge ((1-δ^2)⁻¹ / (Real.log 2 * (c/2)))
  refine ⟨c/2,by positivity,max n j,fun m hm => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hm
  have hlow : (1-δ^2)⁻¹ ≤ (2 : ℝ) ^ (c/2 * m) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    apply le_trans _ (Real.add_one_le_exp _)
    linarith [(div_le_iff₀ H).mp (hj.trans (Nat.cast_le.mpr h₂))]
  rw [← one_div, div_le_iff₀ hp] at hlow
  apply le_trans _ (hn m h₁ δ hd hl)
  conv_rhs =>
    rw [show c*m = c/2*m + c/2*m by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 2 ^ (c/2*m)) hlow).trans_eq (by ring)

end RankTransfer.Products
