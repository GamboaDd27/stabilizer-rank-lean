module

public import RankTransfer.Reflections

/-!
Finite transfer for independent test outcomes. Only the distribution on
the true input factors. Both the instrument and the approximant can be global.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace RankTransfer.Qubits
open Real Pauli
variable {k r : ℕ} {g δ : ℝ}

/-- Equation (6), including deterministic coordinates and the empty product. -/
theorem independent_root_sq {P : Bits k → ℝ} {p : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hP : ∀ a, P a = ∏ i, if a i then p i else 1 - p i) :
    (∑ a, √(P a)) ^ 2 = ∏ i, (1 + 2 * √(p i * (1 - p i))) := by
  let f (i : Fin k) (z : Bool) := if z then p i else 1 - p i
  have hf (i : Fin k) (z : Bool) : 0 ≤ f i z := by
    cases z
    · exact sub_nonneg.mpr (hp i).2
    · exact (hp i).1
  have h (a : Bits k) : √(P a) = ∏ i, √(f i (a i)) := by
    rw [hP]
    exact Real.sqrt_prod _ (fun i _ => hf i (a i))
  simp_rw [h]
  rw [← Fintype.prod_sum (fun i z => √(f i z)), ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  change (√(p i) + √(1 - p i)) ^ 2 = _
  rw [add_sq, Real.sq_sqrt (hp i).1, Real.sq_sqrt (sub_nonneg.mpr (hp i).2),
    Real.sqrt_mul (hp i).1]
  ring

variable {Y : Type} [Fintype Y] {p : Fin k → ℝ}

/-- Transfer any finite overlap bound in T coordinates. Z translations give
the same inequality at every coordinate, so only the origin needs a bound. -/
theorem transfer_of_overlap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S : E → Prop} {x : E} (D : Instrument S (tRays k) Y)
    {C : ℝ} (hC : 0 < C)
    (horigin : ∀ w, RankLE (tRays k) r w →
      ‖w (zeroWord k)‖ ^ 2 * 2 ^ (g*k) ≤ C * r * ‖w‖ ^ 2)
    (hx : ‖x‖ = 1) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (law : ∀ a, (∑ y, ‖D.op y x a‖ ^ 2) = ∏ i, if a i then p i else 1 - p i)
    (ha : Approx S r δ x) :
    (1 - δ ^ 2) / C * (∏ i, (2 : ℝ) ^ g / (1 + 2 * √(p i * (1 - p i)))) ≤ (r : ℝ) := by
  let b := EuclideanSpace.basisFun (Bits k) ℂ
  have shift (a : Bits k) (w : Q k) (hw : RankLE (tRays k) r w) :
      ‖⟪b a, w⟫_ℂ‖ ^ 2 ≤ (r : ℝ) * (C / 2 ^ (g * k)) * ‖w‖ ^ 2 := by
    have h := horigin _ (hw.map _ (t_closed k a))
    have he : permute (toggle a) w (zeroWord k) = w a := by
      change w (toggle a (zeroWord k)) = w a
      rw [show toggle a (zeroWord k) = a by funext i; simp [toggle, zeroWord]]
    rw [he, permute_sq] at h
    rw [basis_coeff, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact h.trans_eq (by ring)
  have h := D.whole b hx (by positivity) shift ha
  have hamb (a : Bits k) : ‖D.amp (b a) x‖ = √(∑ y, ‖D.op y x a‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), Instrument.amp_sq]
    simp only [b, basis_coeff]
  simp_rw [hamb] at h
  rw [independent_root_sq hp law] at h
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), ← mul_div_assoc]
  apply (div_le_iff₀ (Finset.prod_pos fun _ _ => by positivity)).mpr
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
  exact h.trans_eq (by ring)

/-- Proposition 5 for an arbitrary approximating span. The output
coordinates of `D` are in the translated T basis. -/
theorem finite_transfer_rank {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S : E → Prop} {x : E} (D : Instrument S (tRays k) Y)
    (hk : (2 : ℝ) ^ (g * k) ≤ (halfRank k : ℝ)) (hx : ‖x‖ = 1)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (law : ∀ a, (∑ y, ‖D.op y x a‖ ^ 2) = ∏ i, if a i then p i else 1 - p i)
    (ha : Approx S r δ x) :
    (1 - δ ^ 2) / 5 * (∏ i, (2 : ℝ) ^ g / (1 + 2 * √(p i * (1 - p i)))) ≤ (r : ℝ) := by
  refine transfer_of_overlap D (by norm_num : (0 : ℝ) < 5) (fun w hw => ?_) hx hp law ha
  exact (mul_le_mul_of_nonneg_left hk (sq_nonneg _)).trans (overlap_from_half w hw)

/-- Proposition 5 on an arbitrary input register, with the actual approximate
stabilizer rank and no uniform error threshold. -/
theorem finite_transfer {n : ℕ} {x : Q n} (D : Instrument (Ray n) (tRays k) Y)
    (hk : (2 : ℝ) ^ (g * k) ≤ (halfRank k : ℝ)) (hx : ‖x‖ = 1)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (law : ∀ a, (∑ y, ‖D.op y x a‖ ^ 2) = ∏ i, if a i then p i else 1 - p i)
    (hd : 0 ≤ δ) :
    (1 - δ ^ 2) / 5 * (∏ i, (2 : ℝ) ^ g / (1 + 2 * √(p i * (1 - p i)))) ≤
      (chi (Ray n) δ x : ℝ) :=
  finite_transfer_rank D hk hx hp law (chi_attained (S := Ray) (fun _ a => Ray.basis a) hd x)

/-- Parallel preparations supply the factorization in Proposition 5. -/
theorem parallel_transfer {A : Type} [Fintype A] [DecidableEq A]
    (hk : (2 : ℝ) ^ (g * k) ≤ (halfRank k : ℝ))
    {M : Fin k → Y → Bool → A → ℂ} {u : Fin k → Ket A}
    {S : Ket (Words k A) → Prop}
    (ht : ∀ i, IsTP (M i)) (hu : ∀ i, ‖u i‖ = 1)
    (hf : ParallelFree M S (tRays k)) (ha : Approx S r δ (tensor u)) :
    (1 - δ ^ 2) / 5 * (∏ i, (2 : ℝ) ^ g /
      (1 + 2 * √(prob (M i) (u i) true * (1 - prob (M i) (u i) true)))) ≤ (r : ℝ) := by
  let D : Instrument S (tRays k) (Words k Y) :=
    ⟨fun y => act (parallel M y), (parallel_tp M ht).complete, hf⟩
  have hsum (i) : prob (M i) (u i) true + prob (M i) (u i) false = 1 := by
    simpa only [Fintype.sum_bool] using prob_total (ht i) (hu i)
  refine finite_transfer_rank D hk (tensor_unit hu) (fun i => ⟨prob_nonneg _ _ _, ?_⟩) ?_ ha
  · linarith [hsum i, prob_nonneg (M i) (u i) false]
  · intro a
    refine (parallel_prob M u a).trans (Finset.prod_congr rfl fun i _ => ?_)
    cases a i
    · exact eq_sub_of_add_eq' (hsum i)
    · rfl

end RankTransfer.Qubits
