module

public import RankTransfer.TwoPoint

/-!
Two computational rows of a stabilizer state are either supported on
only one branch, or are in the same Pauli orbit. The delicate operation
is a Hadamard on the measured wire. Pull the relative Pauli through the
preparation of the first row and solve the remaining two-point problem.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits.Clifford
open Pauli Complex
variable {n : ℕ} {a b d : Q n} {g : Q n →ₗ[ℂ] Q n}

inductive Linked : Q n → Q n → Prop where
  | left {a : Q n} : Ray n a → Linked a 0
  | right {b : Q n} : Ray n b → Linked 0 b
  | both {a b : Q n} : Ray n a → Orbit a b → Linked a b

theorem zero_ray (n : ℕ) : Ray n 0 := by
  simpa using Ray.scale 0 (Ray.basis (zeroWord n))

theorem Linked.rays (h : Linked a b) : Ray n a ∧ Ray n b := by
  cases h with
  | left h => exact ⟨h, zero_ray _⟩
  | right h => exact ⟨zero_ray _, h⟩
  | both h p => exact ⟨h, p.ray h⟩

theorem Linked.map (h : Linked a b) (hg : Gate g) : Linked (g a) (g b) := by
  cases h with
  | left h => rw [map_zero]; exact .left (hg.ray h)
  | right h => rw [map_zero]; exact .right (hg.ray h)
  | both h p => exact .both (hg.ray h) (p.map hg)

theorem Linked.scale (h : Linked a b) (c : ℂ) : Linked (c • a) (c • b) := by
  cases h with
  | left h => rw [smul_zero]; exact .left (.scale c h)
  | right h => rw [smul_zero]; exact .right (.scale c h)
  | both h p => exact .both (.scale c h) (p.smul c)

theorem Orbit.trans (p : Orbit a b) (q : Orbit b d) : Orbit a d := by
  induction q with
  | refl => exact p
  | x i _ ih => exact ih.x i
  | z i _ ih => exact ih.z i
  | phaseI _ ih => exact ih.phaseI

theorem Orbit.factor (a : Q n) (c : ℂ) (p : Orbit (c • a) b) :
    ∃ v, Orbit a v ∧ b = c • v := by
  induction p with
  | refl => exact ⟨_, .refl, rfl⟩
  | x i _ ih =>
    obtain ⟨v,q,rfl⟩ := ih
    exact ⟨_, q.x i, map_smul _ _ _⟩
  | z i _ ih =>
    obtain ⟨v,q,rfl⟩ := ih
    exact ⟨_, q.z i, map_smul _ _ _⟩
  | phaseI _ ih =>
    obtain ⟨v,q,rfl⟩ := ih
    exact ⟨_, q.phaseI, smul_comm _ _ _⟩

theorem Linked.second (h : Linked a b) (p : Orbit b d) : Linked a d := by
  cases h with
  | left ha =>
    obtain ⟨w, _, e⟩ := Orbit.factor a 0 (show Orbit ((0 : ℂ) • a) d by simpa using p)
    rw [e, zero_smul]
    exact .left ha
  | right hb => exact .right (p.ray hb)
  | both ha q => exact .both ha (q.trans p)

theorem coincident (h : Ray n a) {c : ℂ} (hc : Fourth c) :
    Linked (a + c • a) (a - c • a) := by
  have hsum : Ray n (a + c • a) := by
    simpa [add_smul] using Ray.scale (1+c) h
  rcases hc with rfl | rfl | rfl | rfl
  · rw [one_smul, sub_self]
    exact .left (by simpa using hsum)
  · simp only [neg_smul, one_smul, add_neg_cancel, sub_neg_eq_add]
    exact .right (by simpa [two_smul] using Ray.scale (2 : ℂ) h)
  · apply Linked.both hsum
    convert (Orbit.refl (a := a + I • a)).phaseI.neg using 1
    simp [smul_add, smul_smul, I_mul_I, sub_eq_add_neg]
  · apply Linked.both hsum
    convert (Orbit.refl (a := a + (-I) • a)).phaseI using 1
    simp [smul_add, smul_smul, I_mul_I, add_comm]

theorem basis_mix (x : Bits n) (p : Orbit (ket x) b) : Linked (ket x + b) (ket x - b) := by
  obtain ⟨y,c,hc,rfl⟩ := p.basis
  by_cases h : x = y
  · subst y
    exact coincident (.basis x) hc
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  apply Linked.both (two_point i hi hc)
  cases hx : x i
  · have hy : y i = true := by cases hy : y i <;> simp_all
    convert (Orbit.refl (a := ket x + c • ket y)).z i using 1
    rw [map_add, map_smul, z_ket, z_ket]
    simp [signBit, hx, hy, sub_eq_add_neg]
  · have hy : y i = false := by cases hy : y i <;> simp_all
    convert ((Orbit.refl (a := ket x + c • ket y)).z i).neg using 1
    rw [map_add, map_smul, z_ket, z_ket]
    simp [signBit, hx, hy, sub_eq_add_neg, add_comm]

private theorem gate_mix (hg : Gate g) (p : Orbit (g a) b)
    (ih : ∀ {w}, Orbit a w → Linked (a+w) (a-w)) :
    Linked (g a + b) (g a - b) := by
  obtain ⟨v,q,rfl⟩ := hg.pull p
  rw [← map_add, ← map_sub]
  exact (ih q).map hg

theorem mix (h : Ray n a) (p : Orbit a b) : Linked (a+b) (a-b) := by
  induction h generalizing b with
  | basis x => exact basis_mix x p
  | @scale v c _ ih =>
    obtain ⟨w,q,rfl⟩ := Orbit.factor v c p
    rw [← smul_add, ← smul_sub]
    exact (ih q).scale c
  | had i _ ih => exact gate_mix (.h i) p ih
  | s i _ ih => exact gate_mix (.s i) p ih
  | cnot h _ ih => exact gate_mix (.c h) p ih
  | mask x _ ih => exact gate_mix (.m x) p ih

theorem Linked.mix (h : Linked a b) : Linked (a+b) (a-b) := by
  cases h with
  | left h => rw [add_zero, sub_zero]; exact .both h .refl
  | right h => rw [zero_add, zero_sub]; exact .both h (Orbit.neg .refl)
  | both h p => exact Clifford.mix h p

/-- A CNOT controlled by a tail bit interchanges the two row entries
    at that bit. In the sum/difference basis it just signs the difference. -/
theorem Linked.exchange (h : Linked a b) (i : Fin n) :
    Linked (WithLp.toLp 2 fun w => if w i then b w else a w)
      (WithLp.toLp 2 fun w => if w i then a w else b w) := by
  have ht := (h.mix.second (Orbit.z i .refl)).mix.scale (1/2)
  convert ht using 1 <;> apply PiLp.ext <;> intro w <;>
    cases he : w i <;> simp [Z, signBit, he] <;> ring

end RankTransfer.Qubits.Clifford
