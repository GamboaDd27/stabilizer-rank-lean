module

public import RankTransfer.Distill.Trial

/-!
The Steane decoder. Three Z and three X syndrome bits label all
64 outcomes. The zero syndrome retains the two simplex cosets.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace RankTransfer.Qubits.Distill
open Complex

def h2 (b a : Bool) : ℂ := signBit b a * (↑(Real.sqrt 2) / 2 : ℂ)

theorem sqrt2sq : (Real.sqrt 2 : ℂ)^2 = 2 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num), ofReal_ofNat]

theorem h2_tp : IsTP (fun _ : Unit => h2) := by
  intro i j
  cases i <;> cases j <;> simp [gram, h2, signBit, map_ofNat] <;>
    ring_nf <;> norm_num [sqrt2sq]

theorem h2_free : Free h2 := fun {_} {_} {_} hb ha =>
  (Wire.sign hb ha).mul (.const _)

namespace Code

def enc (b : Bool) (i z : Bits 3) : Bits 7 :=
  ![b ^^ i 0, b ^^ i 1, b ^^ i 2, b ^^ i 0 ^^ i 1,
    b ^^ i 0 ^^ i 2 ^^ z 0, b ^^ i 1 ^^ i 2 ^^ z 1,
    b ^^ i 0 ^^ i 1 ^^ i 2 ^^ z 2]

def unpack (x : Bits 7) : Bool × Bits 3 × Bits 3 :=
  let b := x 0 ^^ x 1 ^^ x 3
  let i : Bits 3 := ![x 0 ^^ b, x 1 ^^ b, x 2 ^^ b]
  (b, i, ![x 4 ^^ b ^^ i 0 ^^ i 2, x 5 ^^ b ^^ i 1 ^^ i 2,
      x 6 ^^ b ^^ i 0 ^^ i 1 ^^ i 2])

theorem triple (i : Bits 3) : ![i 0, i 1, i 2] = i := by
  funext j
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun j => Fin.cases rfl (fun l => Fin.elim0 l) j) j) j

theorem triples {R : Type} [AddCommMonoid R] (f : Bits 3 → R) :
    (∑ a, f a) = ∑ i, ∑ j, ∑ k, f ![i,j,k] := by
  have e (n : ℕ) (g : Bits (n+1) → R) :
      (∑ a, g a) = ∑ b, ∑ c : Bits n, g (Fin.cons b c) := by
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) g, Fintype.sum_prod_type]
    rfl
  rw [e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_unique]
  apply congrArg f
  funext l
  refine Fin.cases rfl (fun l => Fin.cases rfl (fun l =>
    Fin.cases rfl (fun u => Fin.elim0 u) l) l) l

theorem bij : Function.Bijective (fun p : Bool × Bits 3 × Bits 3 => enc p.1 p.2.1 p.2.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨Function.LeftInverse.injective (g := unpack) ?_, by simp [Bits, Words]⟩
  rintro ⟨b,i,z⟩
  have he : ∀ b a c d u v w : Bool,
      unpack (enc b ![a,c,d] ![u,v,w]) = (b, ![a,c,d], ![u,v,w]) := by decide
  rw [← triple i, ← triple z]
  exact he _ _ _ _ _ _ _

theorem enc_eq (b c : Bool) (i j z t : Bits 3) :
    enc b i z = enc c j t ↔ b = c ∧ i = j ∧ z = t := by
  simpa only [Prod.mk.injEq] using bij.1.eq_iff (a := (b,i,z)) (b := (c,j,t))

theorem enc_wired {n} {b : Bits n → Bool} {i : Bits n → Bits 3}
    (hb : Wire n b) (hi : wired i) (z : Bits 3) :
    wired (fun w => enc (b w) (i w) z) := by
  intro j
  refine Fin.cases (hb.xor (hi 0)) (fun j => ?_) j
  refine Fin.cases (hb.xor (hi 1)) (fun j => ?_) j
  refine Fin.cases (hb.xor (hi 2)) (fun j => ?_) j
  refine Fin.cases ((hb.xor (hi 0)).xor (hi 1)) (fun j => ?_) j
  refine Fin.cases (((hb.xor (hi 0)).xor (hi 2)).xor (.const (z 0))) (fun j => ?_) j
  refine Fin.cases (((hb.xor (hi 1)).xor (hi 2)).xor (.const (z 1))) (fun j => ?_) j
  exact Fin.cases ((((hb.xor (hi 0)).xor (hi 1)).xor (hi 2)).xor (.const (z 2))) (fun l => Fin.elim0 l) j

def walsh (k i : Bits 3) := ∏ l, h2 (k l) (i l)

theorem orth (i j : Bits 3) :
    (∑ k, conj (walsh k i) * walsh k j) = if i = j then 1 else 0 := by
  have h := parallel_tp (fun _ : Fin 3 => fun _ : Unit => h2) (fun _ => h2_tp) i j
  rw [gram, Fintype.sum_unique] at h
  exact h

def Kraus (s : Bits 3 × Bits 3) (b : Bool) (x : Bits 7) :=
  ∑ i, walsh s.2 i * (if x = enc b i s.1 then 1 else 0)

theorem entry (s : Bits 3 × Bits 3) (b c : Bool) (i z : Bits 3) :
    Kraus s b (enc c i z) = if c = b ∧ z = s.1 then walsh s.2 i else 0 := by
  by_cases h : c = b <;> by_cases e : z = s.1 <;> simp [Kraus, enc_eq, h, e]

theorem complete : IsTP Kraus := by
  intro x y
  obtain ⟨⟨b,i,z⟩,rfl⟩ := bij.2 x
  obtain ⟨⟨c,j,t⟩,rfl⟩ := bij.2 y
  rw [gram, Fintype.sum_prod_type]
  by_cases h : b = c <;> by_cases e : z = t <;>
    simp [entry, enc_eq, h, e, ite_and, apply_ite (conj : ℂ → ℂ), Finset.sum_ite_irrel, orth]

abbrev decoder : Trial (Bits 7) Bool where
  Y := Bits 3 × Bits 3
  M := Kraus
  ok s := decide (s = (zeroWord 3, zeroWord 3))
  tp := complete
  free s := by
    intro n b x hb hx
    unfold Kraus
    apply Ports.sum
    intro m p i hi
    apply Factor.mul
    · exact Factor.prod _ (fun j => h2_free (Wire.const _) (hi j))
    · exact bitEq (Ports.rename hx p) (enc_wired (Ports.rename hb p) hi s.1)

theorem accepted (ρ : Bits 7 → Bits 7 → ℂ) (b c : Bool) :
    (∑ s, block (decoder.ok s) * evolve (decoder.M s) ρ b c) =
    (∑ i, ∑ j, ρ (enc b i (zeroWord 3)) (enc c j (zeroWord 3))) / 8 := by
  have e (i : Bits 3) : walsh (zeroWord 3) i = (Real.sqrt 2 : ℂ)/4 := by
    simp [walsh, h2, zeroWord, signBit]
    ring_nf
    rw [show (Real.sqrt 2 : ℂ)^3 = (Real.sqrt 2 : ℂ)^2 * (Real.sqrt 2 : ℂ) by ring, sqrt2sq]; ring
  simp [block]
  unfold evolve Kraus
  simp only [e, map_sum, map_mul, apply_ite (conj : ℂ → ℂ), map_one, map_zero, conj_ofReal, map_div₀, map_ofNat,
    Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_ite, ite_mul]
  ring_nf
  rw [sqrt2sq]; ring

end Code
end RankTransfer.Qubits.Distill
