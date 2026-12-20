module

public import RankTransfer.Catalysis.Chain
public import RankTransfer.FaceCircuit
public import RankTransfer.Equivalence

/-!
Appending one T state preserves norms and multiplies the branch
rank by at most two, irrespective of the number of CCZ blocks.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace RankTransfer.Qubits.Catalysis
open Pauli Distill Complex Concentration

open Concentrate (Triple)
variable {j l r : ℕ}

theorem magic_norm (l : ℕ) : ‖copies l magic‖ = 1 := by
  have h := decode_sq (origin l)
  rw [decode_origin, origin_norm] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h

theorem magic_unit : ‖magic‖ = 1 := by
  have e : permute (Equiv.funUnique (Fin 1) Bool).symm (copies 1 magic) = magic := by
    apply PiLp.ext; intro b; simp [permute, copies, tensor]
  have h := permute_sq (Equiv.funUnique (Fin 1) Bool).symm (copies 1 magic)
  rw [e, t_unit] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h

theorem joint_norm (v : Ket (Words j Triple)) : ‖joint v‖^2 = ‖v‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, joint,
    norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← EuclideanSpace.norm_sq_eq, magic_unit, one_pow, one_mul]

theorem branch_rank (M : Bits l → Source j → ℂ) (hf : Free M)
    {v : Ket (Words j Triple)} (hv : RankLE (blocks 3 j) r v) :
    RankLE (Ray l) (r+r) (act M (joint v)) := by
  let N (b : Bool) (w : Bits l) (a : Words j Triple) := M w (b,a)
  have h (b : Bool) : RankLE (Ray l) r (act (N b) v) := by
    apply hv.map
    rintro _ ⟨s,hs,rfl⟩
    apply Factor.ray
    apply Ports.sum
    intro n p a ha
    apply Factor.mul
    · exact hf (b := fun w => w ∘ p) (a := fun w => (b,a w))
        (fun i => Wire.bit (p i)) ⟨Wire.const _,ha⟩
    · exact rayFactor hs (a := fun w => regroup j 3 Bool (a w))
        (fun i => ha i.divNat i.modNat)
  have e : act M (joint v) =
      magic true • act (N true) v + magic false • act (N false) v := by
    apply PiLp.ext; intro b
    simp [joint, Fintype.sum_prod_type, N, Finset.mul_sum, mul_left_comm]
  rw [e]
  exact ((h true).scale _).add ((h false).scale _)

theorem computational_half {w : Q l} (hw : RankLE (Ray l) r w) :
    ‖⟪copies l magic,w⟫_ℂ‖^2 * halfRank l ≤ 5 * (r : ℝ) * ‖w‖^2 := by
  have he : RankLE (tRays l) r (Parity.encode l w) := by
    apply hw.map (Parity.encode l).toLinearMap
    intro s hs
    change Ray l (decode l (Parity.encode l s))
    rw [Parity.decode_encode]
    exact hs
  have h := overlap_from_half _ he
  rw [← decode_zero, Parity.decode_encode, Parity.encode_sq] at h
  exact h

end RankTransfer.Qubits.Catalysis
