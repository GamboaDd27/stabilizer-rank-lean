module

public import RankTransfer.Grouping

/-!
The local X/Z reduction as a consequence of elementary laws for the cone of
stabilizer rays. We use unnormalized columns, so a zero outcome cannot witness
nonmembership. The laws themselves are inputs, not a formalization of Clifford theory.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Pauli
abbrev Q (n : ℕ) := Ket (Bits n)
variable {n : ℕ}

def supp (v : Q n) := Finset.univ.filter fun z => v z ≠ 0

@[simp] theorem mem_supp (v : Q n) (z : Bits n) : z ∈ supp v ↔ v z ≠ 0 := by
  simp [supp]

def row (v : Q (n+1)) (t : Bool) : Q n :=
  WithLp.toLp 2 fun z => v (Fin.cons t z)

def join (a b : Q n) : Q (n+1) :=
  WithLp.toLp 2 fun w => if w 0 then b (Fin.tail w) else a (Fin.tail w)

def qubit (α β : ℂ) : Q 1 :=
  WithLp.toLp 2 fun w => if w 0 then β else α

theorem join_rows (v : Q (n+1)) : join (row v false) (row v true) = v := by
  apply PiLp.ext
  intro w
  change (if w 0 then v (Fin.cons true (Fin.tail w))
    else v (Fin.cons false (Fin.tail w))) = v w
  split
  · next h => rw [← h, Fin.cons_self_tail]
  · next h =>
      have he : w 0 = false := by cases hh : w 0 <;> simp_all
      rw [← he, Fin.cons_self_tail]

/-- Normalization by a Clifford on the last n wires, flat support, tensor
    closure, and copying a computational bit into a fresh zero ancilla. -/
structure Laws (R : Family Bool) : Prop where
  zero : ∀ n, R n 0
  flat : ∀ n (v : Q n), R n v → ∀ i j, v i ≠ 0 → v j ≠ 0 → ‖v i‖ = ‖v j‖
  size : ∀ n (v : Q n), R n v → v ≠ 0 → ∃ d : ℕ, (supp v).card = 2 ^ d
  prepend : ∀ n (b : Q n), R n b → R (n+1) (join 0 b)
  product : ∀ n (a : Q n) (z : Bits n) (c : ℂ), R n a → a z ≠ 0 →
    R 1 (qubit (a z) (c * a z)) → R (n+1) (join a (c • a))
  copyBit : ∀ n (a b : Q n) (i : Fin n),
    (∀ w, a w ≠ 0 → w i = false) → (∀ w, b w ≠ 0 → w i = true) →
    R n (a + b) → R (n+1) (join a b)
  normalize : ∀ n (a : Q n), R n a → a ≠ 0 →
    ∃ U : Q n ≃ₗ[ℂ] Q n, (∀ v, R n v ↔ R n (U v)) ∧
      (∀ v w, R (n+1) (join v w) ↔ R (n+1) (join (U v) (U w))) ∧
      U a (zeroWord n) ≠ 0 ∧ (∀ z, z ≠ zeroWord n → U a z = 0)

variable {R : Family Bool} (L : Laws R)
include L

private theorem flat_le {v : Q n} (hv : R n v) {j : Bits n} (hj : v j ≠ 0)
    (i : Bits n) : ‖v i‖ ^ 2 ≤ ‖v j‖ ^ 2 := by
  by_cases hi : v i = 0
  · simp [hi]
  · rw [L.flat _ v hv i j hi hj]

/-- If b has a nonzero off-origin entry and a is concentrated at the origin,
    flatness of b and a ± b forces the two supports to be disjoint. -/
private theorem disjoint {a b : Q n} {j : Bits n}
    (ha : a (zeroWord n) ≠ 0) (haj : a j = 0) (hbj : b j ≠ 0)
    (hb : R n b) (hp : R n (a+b)) (hm : R n (a-b)) : b (zeroWord n) = 0 := by
  by_contra h
  have h₁ := flat_le L hp (j := j) (by simp [haj, hbj]) (zeroWord n)
  have h₂ := flat_le L hm (j := j) (by simp [haj, hbj]) (zeroWord n)
  simp only [PiLp.add_apply, PiLp.sub_apply, haj, zero_add, zero_sub, norm_neg] at h₁ h₂
  have h₃ := L.flat _ b hb (zeroWord n) j h hbj
  have h₄ := parallelogram_law_with_norm ℂ (a (zeroWord n)) (b (zeroWord n))
  have h₅ := norm_pos_iff.mpr ha
  rw [h₃] at h₄
  nlinarith only [h₁, h₂, h₄, h₅]

omit L in
private theorem adjacent {d e : ℕ} (h : 2 ^ d + 1 = 2 ^ e) : 2 ^ d = 1 := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [Nat.pow_succ] at h ⊢
    cases e with
    | zero => simp at h
    | succ e => rw [Nat.pow_succ] at h; omega

private theorem one_point {a b : Q n} (ha : a (zeroWord n) ≠ 0)
    (hz : ∀ z, z ≠ zeroWord n → a z = 0) (hb0 : b (zeroWord n) = 0)
    (hb : R n b) (hp : R n (a+b)) (hbne : b ≠ 0) : (supp b).card = 1 := by
  have hin : supp (a+b) = insert (zeroWord n) (supp b) := by
    ext z
    by_cases h : z = zeroWord n
    · simp [h, ha, hb0]
    · simp [h, hz z h]
  have hpne : a+b ≠ 0 := by
    intro h
    have hh := congrArg (fun w : Q n => w (zeroWord n)) h
    simp [ha, hb0] at hh
  obtain ⟨d, hd⟩ := L.size _ b hb hbne
  obtain ⟨e, he⟩ := L.size _ _ hp hpne
  rw [hin, Finset.card_insert_of_notMem (by simp [hb0]), hd] at he
  exact hd.trans (adjacent he)

/-- If all Z and X rows and every computational column are stabilizer rays,
    the original joint state is a stabilizer ray. -/
theorem reconstruct (a b : Q n) (ha : R n a) (hb : R n b)
    (hp : R n (a+b)) (hm : R n (a-b))
    (hc : ∀ z, R 1 (qubit (a z) (b z))) : R (n+1) (join a b) := by
  by_cases ha0 : a = 0
  · rw [ha0]
    exact L.prepend _ _ hb
  obtain ⟨U, hU, hj, h0, hz⟩ := L.normalize _ a ha ha0
  by_cases h : ∃ j, j ≠ zeroWord n ∧ U b j ≠ 0
  · obtain ⟨j, hne, hbj⟩ := h
    have hp' : R n (U a + U b) := by simpa using (hU _).mp hp
    have hm' : R n (U a - U b) := by simpa using (hU _).mp hm
    have hb' := (hU _).mp hb
    have hd := disjoint L h0 (hz j hne) hbj hb' hp' hm'
    have hbne : U b ≠ 0 := fun he => hbj (by simp [he])
    have hone := one_point L h0 hz hd hb' hp' hbne
    have hex : ∃ i, j i = true := by
      by_contra he
      apply hne
      funext i
      change j i = false
      cases hh : j i
      · rfl
      · exact False.elim (he ⟨i, hh⟩)
    obtain ⟨i, hi⟩ := hex
    apply (hj _ _).mpr
    apply L.copyBit _ _ _ i _ _ hp'
    · intro w hw
      have he : w = zeroWord n := by by_contra hh; exact hw (hz w hh)
      rw [he]
      rfl
    · intro w hw
      have he := Finset.card_le_one.mp hone.le w ((mem_supp _ _).mpr hw) j
        ((mem_supp _ _).mpr hbj)
      rw [he, hi]
  · let c := U b (zeroWord n) / U a (zeroWord n)
    have hprop : b = c • a := by
      apply U.injective
      rw [map_smul]
      apply PiLp.ext
      intro z
      rw [PiLp.smul_apply, smul_eq_mul]
      by_cases he : z = zeroWord n
      · rw [he]
        exact (div_mul_cancel₀ _ h0).symm
      · have hzero : U b z = 0 := by by_contra hn; exact h ⟨z, he, hn⟩
        rw [hzero, hz z he, mul_zero]
    have hex : ∃ z, a z ≠ 0 := by
      by_contra he
      apply ha0
      exact PiLp.ext fun z => by by_contra hn; exact he ⟨z, hn⟩
    obtain ⟨z, hzne⟩ := hex
    rw [hprop]
    apply L.product _ _ z c ha hzne
    simpa [hprop] using hc z


/-- Unnormalized paths. Each row consumes one qubit. The last constructor
    measures the n trailing qubits individually and retains the front one. -/
inductive XZPath : {n : ℕ} → Q n → Q 1 → Prop where
  | done (v : Q 1) : XZPath v v
  | z {n : ℕ} (v : Q (n+1)) (t : Bool) {w : Q 1} :
      XZPath (row v t) w → XZPath v w
  | plus {n : ℕ} (v : Q (n+1)) {w : Q 1} :
      XZPath (row v false + row v true) w → XZPath v w
  | minus {n : ℕ} (v : Q (n+1)) {w : Q 1} :
      XZPath (row v false - row v true) w → XZPath v w
  | column {n : ℕ} (v : Q (n+1)) (z : Bits n) :
      XZPath v (qubit (row v false z) (row v true z))

theorem reduce : ∀ (n : ℕ) (v : Q (n+1)), ¬ R (n+1) v →
    ∃ w, XZPath v w ∧ w ≠ 0 ∧ ¬ R 1 w := by
  intro n
  induction n with
  | zero =>
    intro v hv
    exact ⟨v, .done v, fun e => hv (e.symm ▸ L.zero 1), hv⟩
  | succ n ih =>
    intro v hv
    by_contra h
    apply hv
    rw [← join_rows v]
    apply reconstruct L
    · by_contra hh
      obtain ⟨w, path, hw, hR⟩ := ih _ hh
      exact h ⟨w, .z v false path, hw, hR⟩
    · by_contra hh
      obtain ⟨w, path, hw, hR⟩ := ih _ hh
      exact h ⟨w, .z v true path, hw, hR⟩
    · by_contra hh
      obtain ⟨w, path, hw, hR⟩ := ih _ hh
      exact h ⟨w, .plus v path, hw, hR⟩
    · by_contra hh
      obtain ⟨w, path, hw, hR⟩ := ih _ hh
      exact h ⟨w, .minus v path, hw, hR⟩
    · intro z
      by_contra hh
      exact h ⟨_, .column v z, fun e => hh (e.symm ▸ L.zero 1), hh⟩

end RankTransfer.Pauli

