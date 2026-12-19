module

public import RankTransfer.Slicing

/-!
Tensor closure on disjoint sets of wires. The index equivalence can
interleave the registers and includes the case of an empty register.
-/
@[expose] public section
noncomputable section
namespace RankTransfer.Qubits.Clifford
open Pauli Function
variable {n m d : ℕ}

def par (e : Fin n ⊕ Fin m ≃ Fin d) (a : Q n) (b : Q m) : Q d :=
  WithLp.toLp 2 fun w => a (fun i => w (e (.inl i))) * b (fun j => w (e (.inr j)))

theorem par_first (e : Fin n ⊕ Fin m ≃ Fin d) {a : Q n} (b : Q m)
    (h : ∀ x, Ray d (par e (ket x) b)) (ha : Ray n a) : Ray d (par e a b) := by
  let L : Fin n → Fin d := fun i => e (.inl i)
  let R : Fin m → Fin d := fun j => e (.inr j)
  have hin : Injective L := fun _ _ he => Sum.inl.inj (e.injective he)
  have eq (w : Bits d) (i : Fin n) (t : Bool) : update w (L i) t ∘ R = w ∘ R := by
    funext j
    simp [R,L]
  have le (w : Bits d) (i : Fin n) (t : Bool) :
      update w (L i) t ∘ L = update (w ∘ L) i t := update_comp_eq_of_injective w hin i t
  induction ha with
  | basis x => exact h x
  | scale c _ ih =>
    convert Ray.scale c ih using 1
    apply PiLp.ext; intro w
    simp [par, mul_assoc]
  | @had v i _ ih =>
    convert Ray.had (L i) ih using 1
    apply PiLp.ext; intro w
    change H i v (w ∘ L) * b (w ∘ R) =
      (v (update w (L i) false ∘ L) * b (update w (L i) false ∘ R) +
        signBit true (w (L i)) * (v (update w (L i) true ∘ L) * b (update w (L i) true ∘ R))) /
        (↑(Real.sqrt 2) : ℂ)
    rw [le, le, eq, eq]
    simp [H]
    ring
  | @s v i _ ih =>
    convert Ray.s (L i) ih using 1
    apply PiLp.ext; intro w
    simp [par, phase, L, mul_assoc]
  | @cnot v i j hij _ ih =>
    convert Ray.cnot (hin.ne hij) ih using 1
    apply PiLp.ext; intro w
    change cx i j v (w ∘ L) * b (w ∘ R) =
      v (update w (L j) (w (L i) ^^ w (L j)) ∘ L) * b (update w (L j) (w (L i) ^^ w (L j)) ∘ R)
    rw [le, eq]
    rfl
  | @mask v x _ ih =>
    let z : Bits d := fun i => Sum.elim x (fun _ => false) (e.symm i)
    convert Ray.mask z ih using 1
    apply PiLp.ext; intro w
    change ((∏ i, signBit (x i) (w (L i))) * v (w ∘ L)) * b (w ∘ R) =
      (∏ i, signBit (z i) (w i)) * (v (w ∘ L) * b (w ∘ R))
    rw [← e.prod_comp (fun i => signBit (z i) (w i)), Fintype.prod_sum_type]
    simp [z, L, signBit, mul_assoc]

theorem par_ray (e : Fin n ⊕ Fin m ≃ Fin d) {a : Q n} {b : Q m}
    (ha : Ray n a) (hb : Ray m b) : Ray d (par e a b) := by
  refine par_first e b (fun x => ?_) ha
  let p := (Equiv.sumComm (Fin m) (Fin n)).trans e
  have sw : par e (ket x) b = par p b (ket x) := by
    apply PiLp.ext; intro w
    simp [par, p, mul_comm]
  rw [sw]
  refine par_first p (ket x) (fun y => ?_) hb
  let t := Products.joinIndex p Bool
  convert Ray.basis (t (y,x)) using 1
  apply PiLp.ext; intro w
  obtain ⟨⟨r,s⟩,rfl⟩ := t.surjective w
  change ket y (fun i => t (r,s) (p (.inl i))) * ket x (fun j => t (r,s) (p (.inr j))) =
    ket (t (y,x)) (t (r,s))
  simp only [ket_apply, t.injective.eq_iff, Prod.mk.injEq]
  simp [t, Products.joinIndex, ite_and]
  split_ifs <;> simp_all

def front (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) Sum.inr
  left_inv := by
    rintro (i | i)
    · rw [Subsingleton.elim i 0]; rfl
    · rfl
  right_inv i := by refine Fin.cases rfl (fun _ => rfl) i

theorem prepend (a : Q n) (ha : Ray n a) (t : Bool) :
    Ray (n+1) (if t then join 0 a else join a 0) := by
  convert par_ray (front n) (Ray.basis (fun _ => t)) ha using 1
  apply PiLp.ext; intro w
  have h : (fun _ : Fin 1 => w 0) = (fun _ => t) ↔ w 0 = t :=
    ⟨fun e => congrFun e 0, fun e => funext fun _ => e⟩
  change _ = ket (fun _ => t) (fun _ => w 0) * a (Fin.tail w)
  rw [ket_apply, if_congr h rfl rfl]
  cases t <;> cases e : w 0 <;> simp [join, e]

theorem product_one (a : Q n) (z : Bits n) (c : ℂ) (ha : Ray n a) (hz : a z ≠ 0)
    (h : Ray 1 (qubit (a z) (c * a z))) : Ray (n+1) (join a (c • a)) := by
  convert Ray.scale (a z)⁻¹ (par_ray (front n) h ha) using 1
  apply PiLp.ext; intro w
  change _ = (a z)⁻¹ * (qubit (a z) (c * a z) (fun _ => w 0) * a (Fin.tail w))
  cases e : w 0 <;> simp [join, qubit, e] <;> field_simp

theorem copy_bit (a b : Q n) (i : Fin n)
    (ha : ∀ w, a w ≠ 0 → w i = false) (hb : ∀ w, b w ≠ 0 → w i = true)
    (h : Ray n (a+b)) : Ray (n+1) (join a b) := by
  have ht : Ray (n+1) (join (a+b) 0) := prepend _ h false
  convert Ray.cnot (Fin.succ_ne_zero i) ht using 1
  apply PiLp.ext; intro w
  obtain ⟨⟨t,z⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective w
  have ha' : z i = true → a z = 0 := fun he => by
    by_contra hn
    simp [ha z hn] at he
  have hb' : z i = false → b z = 0 := fun he => by
    by_contra hn
    simp [hb z hn] at he
  cases t <;> cases he : z i <;>
    simp [join, cx, he, ha', hb']

theorem product_blocks (m : ℕ) (v : Fin m → Q d) (h : ∀ i, Ray d (v i)) :
    blocks d m (tensor v) := by
  induction m with
  | zero =>
    have ht := blocks_basis d 0 (fun _ => zeroWord d)
    convert ht using 1
    apply PiLp.ext
    intro w
    simp [tensor, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
      Subsingleton.elim w (fun _ => zeroWord d)]
  | succ m ih =>
    obtain ⟨s, hs, he⟩ := ih (fun i => v i.succ) (fun i => h i.succ)
    let one : Fin d ≃ Fin 1 × Fin d :=
      ⟨fun j => (0,j), Prod.snd, fun _ => rfl, fun ij => Prod.ext (Subsingleton.elim _ _) rfl⟩
    let p : Fin d ⊕ Fin (m*d) ≃ Fin ((m+1)*d) :=
      (Equiv.sumCongr one finProdFinEquiv.symm).trans
        ((Equiv.sumProdDistrib _ _ _).symm.trans
          (((front m).prodCongr (Equiv.refl _)).trans finProdFinEquiv))
    refine ⟨_, par_ray p (h 0) hs, ?_⟩
    apply PiLp.ext
    intro w
    have h₀ : (fun i => regroup (m+1) d Bool w (p (.inl i))) = w 0 := by
      funext i
      simp [p, one, regroup, front]
    have h₁ : (fun j => regroup (m+1) d Bool w (p (.inr j))) =
        regroup m d Bool (fun i => w i.succ) := by
      funext j
      obtain ⟨⟨i,l⟩,rfl⟩ := finProdFinEquiv.surjective j
      simp [p, regroup, front]
    change v 0 (fun i => regroup (m+1) d Bool w (p (.inl i))) *
      s (fun j => regroup (m+1) d Bool w (p (.inr j))) = ∏ i, v i (w i)
    rw [h₀, h₁, Fin.prod_univ_succ]
    exact congrArg (v 0 (w 0) * ·) (congrArg (fun a => a.ofLp (fun i => w i.succ)) he)

end RankTransfer.Qubits.Clifford
