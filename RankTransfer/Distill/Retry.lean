module

public import RankTransfer.Distill.Step

/-!
Keep the first successful qubit and measure the discarded qubit.
The same instrument is defined on every input, including failed attempts
and entangled inputs. Only the output law assumes independent copies.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace RankTransfer.Qubits.Distill

namespace Trial
variable {A : Type} [Fintype A] [DecidableEq A] [Ports A] {r : ℕ}

def tr (v : Ket Bool) := ∑ b, v b * conj (v b)

theorem sq (a : ℂ) : a * conj a = ↑(‖a‖^2 : ℝ) := by
  rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

theorem mass (T : Trial A Bool) (x : Ket A) (hx : ‖x‖ = 1) :
    ∑ y, tr (act (T.M y) x) = 1 := by
  simp only [tr, sq, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq, T.tp.complete, hx,
    one_pow, Complex.ofReal_one]

theorem selected (T : Trial A Bool) (x : Ket A) :
    (∑ y, block (T.ok y) * tr (act (T.M y) x)) = ∑ b, T.rho x b b := by
  simp only [tr, rho, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

variable (T : Trial A Bool) (U : Trial (Words r A) Bool)

def route (s : Bool) (u v : Bool → ℂ) (c b : Bool) : ℂ :=
  if s then u b * v c else u c * v b

theorem route_gram (s : Bool) (u v g h : Bool → ℂ) :
    (∑ c, ∑ b, conj (route s u v c b) * route s g h c b) =
    (∑ b, conj (u b) * g b) * ∑ c, conj (v c) * h c := by
  cases s <;> simp [route] <;> ring

def retry : Trial (Words (r+1) A) Bool where
  Y := T.Y × U.Y × Bool
  M y b a := route (T.ok y.1) (fun i => T.M y.1 i (a 0))
    (fun i => U.M y.2.1 i (Fin.tail a)) y.2.2 b
  ok y := T.ok y.1 || U.ok y.2.1
  tp a d := by
    have e : a = d ↔ a 0 = d 0 ∧ Fin.tail a = Fin.tail d :=
      ⟨by rintro rfl; simp, fun h => by
        rw [← Fin.cons_self_tail a, h.1, h.2, Fin.cons_self_tail]⟩
    simp only [gram, Fintype.sum_prod_type, route_gram]
    rw [show (∑ y, ∑ z, (∑ b, conj (T.M y b (a 0)) * T.M y b (d 0)) *
        ∑ c, conj (U.M z c (Fin.tail a)) * U.M z c (Fin.tail d)) =
        gram T.M (a 0) (d 0) * gram U.M (Fin.tail a) (Fin.tail d) by
          rw [gram, gram, Finset.sum_mul_sum]]
    simp [T.tp _, U.tp _, e, ite_and]
    split_ifs <;> rfl
  free y := by
    intro n b a hb ha
    have he : wired (fun w => Fin.tail (a w)) := fun i => ha i.succ
    unfold route
    cases T.ok y.1
    · exact (T.free _ (Wire.const _) (ha 0)).mul (U.free _ hb he)
    · exact (T.free _ hb (ha 0)).mul (U.free _ (Wire.const _) he)

theorem retry_apply (x : Ket A) (y : T.Y) (z : U.Y) (c b : Bool) :
    act ((T.retry U).M (y,z,c)) (copies (r+1) x) b =
    route (T.ok y) (act (T.M y) x).ofLp (act (U.M z) (copies r x)).ofLp c b := by
  rw [act_apply, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r+1) => A))
    (fun a => (T.retry U).M (y,z,c) b a * copies (r+1) x a), Fintype.sum_prod_type]
  have e (a : A) (d : Words r A) :
      copies (r+1) x (Fin.cons a d) = x a * copies r x d := by
    simp [copies, tensor, Fin.prod_univ_succ]
  simp only [retry, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons,
    e, route, act_apply]
  cases T.ok y <;> simp only [ite_true, Bool.false_eq_true, ite_false, Finset.sum_mul_sum] <;>
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_ <;> ring

private theorem route_rho (s t : Bool) (u v : Ket Bool) (b d : Bool) :
    (∑ c, block (s || t) * route s u.ofLp v.ofLp c b * conj (route s u.ofLp v.ofLp c d)) =
    block s * u b * conj (u d) * tr v +
      (1 - block s) * tr u * (block t * v b * conj (v d)) := by
  cases s <;> cases t <;> simp [block, route, tr] <;> ring

theorem rho_retry (x : Ket A) (hx : ‖x‖ = 1) (b d : Bool) :
    (T.retry U).rho (copies (r+1) x) b d =
      T.rho x b d + (1 - ∑ i, T.rho x i i) * U.rho (copies r x) b d := by
  let u y := act (T.M y) x
  let v z := act (U.M z) (copies r x)
  change (∑ y : T.Y × U.Y × Bool, block (T.ok y.1 || U.ok y.2.1) *
    act ((T.retry U).M y) (copies _ x) b * conj (act ((T.retry U).M y) (copies _ x) d)) = _
  simp only [Fintype.sum_prod_type, retry_apply, route_rho, Finset.sum_add_distrib]
  have hm : (∑ y, (1 - block (T.ok y)) * tr (u y)) = 1 - ∑ i, T.rho x i i := by
    simp only [u, sub_mul, one_mul, Finset.sum_sub_distrib, mass T x hx, selected]
  rw [← hm]
  congr 1
  · have h := mass U _ (copies_unit hx r)
    simp_rw [← Finset.mul_sum, h, mul_one]
    rfl
  · rw [rho, Finset.sum_mul_sum]

end Trial

variable {A : Type} [Fintype A] [DecidableEq A] [Ports A]

theorem retries (T : Trial A Bool) (x : Ket A) (hx : ‖x‖ = 1) (p s : ℝ)
    (h : ∀ b c, T.rho x b c = p * axis s b c) (r : ℕ) (hr : 0 < r) :
    ∃ D : Trial (Words r A) Bool, ∀ b c,
      D.rho (copies r x) b c = ↑(1 - (1-p)^r) * axis s b c := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases he : r = 0
    · subst r
      refine ⟨T.one, ?_⟩
      rw [Trial.rho_one, pow_one, sub_sub_cancel]
      exact h
    obtain ⟨U,hu⟩ := ih (Nat.pos_of_ne_zero he)
    refine ⟨T.retry U, ?_⟩
    intro b c
    have ht : (∑ i, T.rho x i i) = p := by simp [h, axis, signBit]; ring
    rw [Trial.rho_retry _ _ _ hx, ht, h, hu, pow_succ]
    push_cast
    ring

end RankTransfer.Qubits.Distill
