module

public import RankTransfer.Distill.Trial
public import RankTransfer.Concentration

/-!
Select successful output registers. Removing the known zero
registers is an isometry on the support of each branch, even
when the inputs of the parallel trials are entangled.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits.Distill
open Pauli Flagged

namespace Survivors

variable {Y : Type} {n d : ℕ} (ok : Y → Bool) (y : Words n Y)

/-- Number the successful positions. Any enumeration gives the same
tensor power because all retained outputs are proportional to one ket. -/
def position : {i // ok (y i)} ≃ Fin (count ok y) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype, count])

def fill (b : Words (count ok y) (Bits d)) (i : Fin n) : Bits d :=
  if h : ok (y i) then b (position ok y ⟨i,h⟩) else zeroWord d

theorem fill_injective : Function.Injective (fill (d := d) ok y) := by
  intro b c e
  funext j
  obtain ⟨⟨i,h⟩,rfl⟩ := (position ok y).surjective j
  simpa [fill, h] using congrFun e i

theorem fill_mem (w : Words n (Bits d)) (h : ∀ i, ¬ ok (y i) → w i = zeroWord d) :
    w ∈ Set.range (fill ok y) := by
  refine ⟨fun j => w ((position ok y).symm j).val, ?_⟩
  funext i
  by_cases hi : ok (y i)
  · simp [fill, hi]
  · simp [fill, hi, h i hi]

theorem fill_wired {m : ℕ} {b : Bits m → Words (count ok y) (Bits d)} (h : wired b) :
    wired (fun w => fill ok y (b w)) := by
  intro i
  by_cases hi : ok (y i)
  · simp only [fill, dite_eq_left hi]
    exact h _
  · simp only [fill, dite_eq_right hi]
    exact fun _ => Wire.const _

def trim : Ket (Words n (Bits d)) →ₗ[ℂ] Ket (Words (count ok y) (Bits d)) where
  toFun v := WithLp.toLp 2 fun b => v (fill ok y b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {A : Type} [Fintype A] (M : Y → Bits d → A → ℂ)

theorem trim_norm (hz : ∀ t, ¬ ok t → ∀ b, b ≠ zeroWord d → ∀ a, M t b a = 0)
    (v : Ket (Words n A)) :
    ‖trim ok y (act (parallel (fun _ => M) y) v)‖^2 =
      ‖act (parallel (fun _ => M) y) v‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Fintype.sum_of_injective _ (fill_injective ok y) _ _ ?_ (fun _ => rfl)
  intro w hw
  have e : ¬ ∀ i, ¬ ok (y i) → w i = zeroWord d := fun h => hw (fill_mem ok y w h)
  push Not at e
  obtain ⟨i,hi,hw⟩ := e
  have h : act (parallel (fun _ => M) y) v w = 0 := by
    rw [act_apply]
    exact Finset.sum_eq_zero fun a _ =>
      mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (hz _ hi _ hw (a i))) _
  rw [h, norm_zero, zero_pow (by decide)]

theorem trim_output (x : Ket A) (u : Q d)
    (hs : ∀ t, ok t → ∃ c : ℂ, act (M t) x = c • u) :
    ∃ c : ℂ, trim ok y (act (parallel (fun _ => M) y) (copies n x)) =
      c • copies (count ok y) u := by
  have he (t : Y) : ∃ c : ℂ, ∀ b, act (M t) x (if ok t then b else zeroWord d) =
      c * if ok t then u b else 1 := by
    by_cases h : ok t
    · obtain ⟨c,hc⟩ := hs t h
      exact ⟨c, fun b => by simp only [h, ite_true, hc, PiLp.smul_apply, smul_eq_mul]⟩
    · exact ⟨act (M t) x (zeroWord d), fun b => by simp only [ite_eq_right h, mul_one]⟩
  choose c hc using he
  refine ⟨∏ i, c (y i), ?_⟩
  apply PiLp.ext; intro b
  refine (parallel_entry (fun _ => M) (fun _ => x) y (fill ok y b)).trans ?_
  have e (i : Fin n) : act (M (y i)) x (fill ok y b i) =
      c (y i) * (if h : ok (y i) then u (b (position ok y ⟨i,h⟩)) else 1) := by
    by_cases h : ok (y i)
    · simpa only [fill, h, dite_true, ite_true] using hc (y i) (b (position ok y ⟨i,h⟩))
    · simpa only [fill, dite_eq_right h, ite_eq_right h] using hc (y i) (zeroWord d)
  simp only [e, Finset.prod_mul_distrib, PiLp.smul_apply, smul_eq_mul]
  rw [Fintype.prod_dite]
  simp only [Finset.prod_const_one, mul_one]
  exact congrArg _ ((position ok y).prod_comp (fun j => u (b j)))

end Survivors
end RankTransfer.Qubits.Distill
