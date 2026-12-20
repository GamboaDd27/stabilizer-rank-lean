module

public import RankTransfer.RegisterProduct

/-!
Stabilizer path sums. A diagonal factor may be used on any collection of
wires, with any spectator qubits. Summation adds a fresh |+⟩ wire and
postselects it in the X basis. Scalars include both normalization factors.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits.Distill
open Pauli Clifford Complex

variable {n m : ℕ}

/-- Multiplication by this function preserves rays under every wire substitution. -/
def Factor (f : Bits n → ℂ) : Prop :=
  ∀ ⦃m : ℕ⦄ (p : Fin n → Fin m) (v : Q m), Ray m v →
    Ray m (WithLp.toLp 2 fun w => f (w ∘ p) * v w)

namespace Factor
variable {f g : Bits n → ℂ}

theorem const (c : ℂ) : Factor (n := n) (fun _ => c) :=
  fun {_} _ _ h => Ray.scale c h

theorem mul (hf : Factor f) (hg : Factor g) : Factor (fun w => f w * g w) := by
  intro m p v h
  simpa only [WithLp.ofLp_toLp, mul_assoc] using hf p _ (hg p v h)

theorem prod {ι : Type} [Fintype ι] (f : ι → Bits n → ℂ)
    (h : ∀ i, Factor (f i)) : Factor (fun w => ∏ i, f i w) := by
  have hp := Finset.prod_induction (s := Finset.univ) f Factor
    (fun _ _ a b => a.mul b) (const 1) (fun i _ => h i)
  simpa only [← Finset.prod_apply] using hp

private theorem unitLift (v : Q n) (h : Ray n v) :
    Ray (n+1) (WithLp.toLp 2 fun w => v (Fin.tail w)) := by
  have h0 : Ray (n+1) (join v 0) := prepend v h false
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  convert Ray.scale (Real.sqrt 2 : ℂ) (Ray.had 0 h0) using 1
  apply PiLp.ext
  intro w
  simp [H, join]
  field_simp

theorem ray (hf : Factor f) : Ray n (WithLp.toLp 2 f) := by
  have h : ∀ k, Ray k (WithLp.toLp 2 fun _ => 1) := by
    intro k
    induction k with
    | zero =>
      convert Ray.basis (zeroWord 0) using 1
      apply PiLp.ext
      intro w
      change (1 : ℂ) = ket _ w
      simp [Subsingleton.elim w (zeroWord 0)]
    | succ k ih => exact unitLift _ ih
  simpa using hf id _ (h n)

theorem sumBit {F : Bits n → Bool → ℂ}
    (h : ∀ {m : ℕ} (p : Fin n → Fin m) (i : Fin m),
      Factor (fun w => F (w ∘ p) (w i))) :
    Factor (fun w => ∑ b, F w b) := by
  intro m p v hv
  have he := (h (Fin.succ ∘ p) 0) id _ (unitLift _ hv)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  convert Ray.scale (Real.sqrt 2 : ℂ) (row_ray (Ray.had 0 he) false) using 1
  apply PiLp.ext
  intro w
  have a (b : Bool) : (Fin.cons b w : Bits (m+1)) ∘ (Fin.succ ∘ p) = w ∘ p := by funext i; simp
  simp [row, H, a, signBit, add_mul, add_comm]
  field_simp

end Factor

inductive Wire (n : ℕ) : (Bits n → Bool) → Prop where
  | bit (i : Fin n) : Wire n (fun w => w i)
  | const (b : Bool) : Wire n (fun _ => b)
  | xor {x y} : Wire n x → Wire n y → Wire n (fun w => x w ^^ y w)

namespace Wire
variable {x y : Bits n → Bool}

theorem ren (h : Wire n x) (p : Fin n → Fin m) : Wire m (fun w => x (w ∘ p)) := by
  induction h with
  | bit i => exact .bit (p i)
  | const b => exact .const b
  | xor _ _ a b => exact .xor a b

private theorem z (i : Fin n) : Factor (fun w => signBit true (w i)) := by
  intro m p v h
  change Ray m (Z (p i) v)
  rw [z_ph]
  exact .s _ (.s _ h)

private theorem cz (i j : Fin n) : Factor (fun w => signBit (w i) (w j)) := by
  by_cases h : i = j
  · subst j
    convert z i using 1
    funext w; cases w i <;> rfl
  intro m p v hv
  by_cases e : p i = p j
  · convert z (p j) id v hv using 1
    apply PiLp.ext; intro w
    simp only [Function.comp_apply, e, id_eq]
    cases w (p j) <;> rfl
  -- S on the parity wire together with S† on both inputs implements CZ.
  have hj := Ray.s (p j) (Ray.s (p j) (Ray.s (p j) hv))
  have hi := Ray.s (p i) (Ray.s (p i) (Ray.s (p i) hj))
  convert Ray.cnot e (Ray.s (p j) (Ray.cnot e hi)) using 1
  apply PiLp.ext
  intro w
  simp [cx, phase, Function.update_of_ne e]
  cases h₁ : w (p i) <;> cases h₂ : w (p j) <;> simp [signBit, ← mul_assoc, I_mul_I]

theorem sign (a : Wire n x) (b : Wire n y) : Factor (fun w => signBit (x w) (y w)) := by
  have ex (s t u : Bool) : signBit (s ^^ t) u = signBit s u * signBit t u := by
    cases s <;> cases t <;> cases u <;> simp [signBit]
  have sw (s t : Bool) : signBit s t = signBit t s := by cases s <;> cases t <;> rfl
  have aux {f g : Bits n → Bool} (hf : Wire n f)
      (base : ∀ i, Factor (fun w => signBit (w i) (g w)))
      (one : Factor (fun w => signBit true (g w))) :
      Factor (fun w => signBit (f w) (g w)) := by
    induction hf with
    | bit i => exact base i
    | const c => cases c; exact Factor.const 1; exact one
    | xor _ _ h k => simp_rw [ex]; exact h.mul k
  apply aux a
  · intro i
    simp_rw [show ∀ w : Bits n, signBit (w i) (y w) = signBit (y w) (w i) from fun _ => sw _ _]
    exact aux b (fun j => cz j i) (z i)
  · simp_rw [sw true]
    exact aux b (fun j => by simp_rw [sw _ true]; exact z j) (Factor.const (-1))

theorem s (h : Wire n x) : Factor (fun w => if x w then I else 1) := by
  induction h with
  | bit i => exact fun {_} p _ hv => Ray.s (p i) hv
  | const b => exact Factor.const _
  | @xor x y a b u v =>
    convert (u.mul v).mul (a.sign b) using 1
    funext w
    cases ex : x w <;> cases ey : y w <;> simp [signBit, ex, ey, I_mul_I]

theorem delta (a : Wire n x) (b : Wire n y) :
    Factor (fun w => if x w = y w then 1 else 0) := by
  have e (s t : Bool) :
      (if s = t then (1 : ℂ) else 0) = ∑ i, signBit i s * signBit i t * (1/2) := by
    cases s <;> cases t <;> simp [signBit]
    ring
  simp_rw [e]
  apply Factor.sumBit
  intro m p i
  exact (((bit i).sign (a.ren p)).mul ((bit i).sign (b.ren p))).mul (.const _)

end Wire

/-- Affine substitutions into a register, including repeated and fixed bits. -/
class Ports (A : Type) [Fintype A] where
  wired : {n : ℕ} → (Bits n → A) → Prop
  rename : ∀ {n m} {a : Bits n → A}, wired a → ∀ p : Fin n → Fin m,
    wired (fun w => a (w ∘ p))
  sum : ∀ {n} {F : Bits n → A → ℂ},
    (∀ {m} (p : Fin n → Fin m) {a : Bits m → A}, wired a →
      Factor (fun w => F (w ∘ p) (a w))) → Factor (fun w => ∑ b, F w b)

export Ports (wired)

instance : Ports Bool where
  wired := Wire _
  rename h p := Wire.ren h p
  sum h := Factor.sumBit (fun p i => h p (.bit i))

variable {A B : Type} [Fintype A] [Ports A] [Fintype B] [Ports B]

instance : Ports (A × B) where
  wired := fun a => wired (fun w => (a w).1) ∧ wired (fun w => (a w).2)
  rename h p := ⟨Ports.rename h.1 p, Ports.rename h.2 p⟩
  sum := by
    intro n F h
    simp_rw [Fintype.sum_prod_type]
    apply Ports.sum
    intro m p a ha
    apply Ports.sum
    intro l q b hb
    exact h (q ∘ p) (a := fun w => (a (w ∘ q), b w)) ⟨Ports.rename ha q, hb⟩

instance (k : ℕ) : Ports (Fin k → A) where
  wired := fun a => ∀ i, wired (fun w => a w i)
  rename h p i := Ports.rename (h i) p
  sum := by
    intro n F h
    induction k generalizing n with
    | zero =>
      simp only [Fintype.sum_unique]
      exact h id (a := fun _ => default) (fun i => Fin.elim0 i)
    | succ k ih =>
      have e (w : Bits n) : (∑ b, F w b) =
          ∑ b : A, ∑ c : Words k A, F w (Fin.cons b c) := by
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => A)) (F w),
          Fintype.sum_prod_type]
        rfl
      simp_rw [e]
      apply Ports.sum
      intro m p a ha
      apply ih
      intro l q c hc
      apply h (q ∘ p) (a := fun w => Fin.cons (a (w ∘ q)) (c w))
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using Ports.rename ha q
      · simpa using hc j

/-- A matrix entry remains a stabilizer factor on affine input and output wires. -/
def Free (M : B → A → ℂ) : Prop :=
  ∀ ⦃n⦄ {b : Bits n → B} {a : Bits n → A}, wired b → wired a →
    Factor (fun w => M (b w) (a w))

theorem bitEq {a b : Bits n → Bits m} (ha : wired a) (hb : wired b) :
    Factor (fun w => if a w = b w then 1 else 0) := by
  have e (w : Bits n) : (if a w = b w then (1 : ℂ) else 0) =
      ∏ i, if a w i = b w i then 1 else 0 := by
    rw [Fintype.prod_boole]; simp [funext_iff]
  simp_rw [e]
  exact Factor.prod _ (fun i => Wire.delta (ha i) (hb i))

/-- Expand each generator of a ray into products and sums of diagonal factors. -/
theorem rayFactor {v : Q n} (h : Ray n v) {a : Bits m → Bits n} (ha : wired a) :
    Factor (fun w => v (a w)) := by
  induction h generalizing m with
  | basis b =>
    change Factor (fun w => ket b (a w))
    simp_rw [ket_apply]
    exact bitEq ha (b := fun _ => b) (fun i => Wire.const _)
  | scale c _ ih => exact (Factor.const c).mul (ih ha)
  | s i _ ih => exact (Wire.s (ha i)).mul (ih ha)
  | mask b _ ih =>
    exact (Factor.prod _ (fun i => (Wire.const (b i)).sign (ha i))).mul (ih ha)
  | @cnot v i t _ _ ih =>
    apply ih (a := fun w => Function.update (a w) t (a w i ^^ a w t))
    intro j
    by_cases hj : j = t
    · subst j
      simp only [Function.update_self]
      exact Wire.xor (ha _) (ha _)
    · simp only [Function.update_of_ne hj]
      exact ha j
  | @had v i _ ih =>
    have e (w : Bits n) : H i v w = ∑ b, signBit (w i) b *
        v (Function.update w i b) * (1 / (Real.sqrt 2 : ℂ)) := by
      cases h : w i <;> simp [H, signBit, h] <;> ring
    simp_rw [e]
    apply Ports.sum
    intro l p b hb
    apply Factor.mul _ (.const _)
    apply Factor.mul (Wire.sign (Ports.rename (ha i) p) hb)
    apply ih (a := fun w => Function.update (a (w ∘ p)) i (b w))
    intro j
    by_cases hj : j = i
    · subst j; simp only [Function.update_self]; exact hb
    · simp only [Function.update_of_ne hj]; exact Ports.rename (ha j) p

end RankTransfer.Qubits.Distill
