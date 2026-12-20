import RankTransfer
open RankTransfer
#print axioms Instrument.single
#print axioms Instrument.whole
#print axioms parallel_tp
#print axioms root_factor
#print axioms independent_blocks
#print axioms finite_chi
#print axioms universal
#print axioms near_one
#print axioms Pauli.reduce
#print axioms Steane.uniform_gap
#print axioms Steane.finite_with_leaves
#print axioms Qubits.seed_of_fidelity
#print axioms Qubits.build_preparation
#print axioms Qubits.all_pure
#print axioms Qubits.all_pure_near_one
#print axioms Flagged.transfer
#print axioms Face.output_eq
#print axioms Face.error_bound
#print axioms Qubits.face_bound
#print Qubits.TFidelity
#print Qubits.SteaneImplementation
#check Qubits.all_pure
#check Qubits.all_pure_near_one
#check Qubits.face_bound
#print axioms Averaging.half_to_overlap
#print axioms Qubits.phaseOrbit
#print axioms Qubits.overlap_from_half
#print axioms Qubits.blocks_from_half
#print axioms Qubits.all_of_half
#print axioms Qubits.t_nonstabilizer
#print axioms Qubits.half_of_all
#print axioms Qubits.hardness_iff
#print Qubits.THard
#print Qubits.AllHard
#print Pauli.Laws
#print SliceClosed
#check Qubits.hardness_iff

#print axioms Concentration.branch
#print axioms Concentration.transfer
#print axioms Concentration.rank_bound
#print axioms Concentration.face_probability
#print axioms Concentration.ccz_unit
#print axioms Concentration.face_unit
#print axioms Concentration.face_ccz_bound
#print axioms Concentration.face_floor
#print axioms Concentration.face_ccz_floor
#print axioms Products.select
#print axioms Products.pack
#print axioms Products.separated_compact
#print axioms Products.continuous_error
#print axioms Products.local_test
#print axioms Products.finite_cover
#print axioms Products.hit_sum
#print axioms Products.many_groups
#print axioms Products.positive_to_uniform
#print axioms Products.uniform_to_exponential
#print axioms Products.truncate
#print axioms Products.product_basis
#print axioms Products.local_cost
#print axioms Products.product_upper
#print axioms Products.exponential_to_gap
#print axioms Products.product_criterion

#print Concentration.CCZFidelity
#print Concentration.Fidelity
#print Concentration.FaceTrials
#print Concentration.Runs
#print Concentration.faceBase
#print Concentration.qCCZ
#check Concentration.face_ccz_bound
#check Concentration.face_ccz_floor
#print Products.RestrictionClosed
#print Products.BasisLaws
#print Products.gap
#print Products.PositiveGap
#print Products.Exponential
#print Products.UniformGrowth
#check Products.product_upper
#check Products.exponential_to_gap
#check Products.positive_to_uniform
#check Products.product_criterion

-- Concrete Clifford laws, the parity instrument and variable-width products.
#print axioms Qubits.ray_iff_row_form
#print axioms Qubits.ray_iff_prepared
#print axioms Qubits.pauli_laws
#print axioms Qubits.slice_ray
#print axioms Qubits.slice_blocks
#print axioms Qubits.restriction_blocks
#print axioms Qubits.basis_laws
#print axioms Qubits.Parity.accepted_eq
#print axioms Qubits.Parity.translated
#print axioms Qubits.Parity.repeat_trial
#print axioms Qubits.face_runs
#print axioms Qubits.face_bound_concrete
#print axioms Qubits.half_of_all_concrete
#print axioms Qubits.hardness_iff_concrete
#print axioms Qubits.all_pure_concrete
#print axioms Concentration.face_ccz_floor_concrete
#print axioms Products.exponential_to_gap_concrete
#print axioms Products.positive_to_uniform_concrete
#print axioms Products.product_criterion_concrete
#print axioms Products.chi_pad
#print axioms Products.gap_pad
#print axioms Products.padded_rank
#print axioms Products.variable_necessity
#print axioms Products.variable_uniform
#print axioms Products.variable_criterion
#check Qubits.ray_iff_row_form
#check Qubits.pauli_laws
#check Qubits.slice_blocks
#check Qubits.restriction_blocks
#check Qubits.basis_laws
#check Qubits.face_runs
#check Qubits.face_bound_concrete
#check Qubits.half_of_all_concrete
#check Qubits.hardness_iff_concrete
#check Qubits.all_pure_concrete
#check Concentration.face_ccz_floor_concrete
#check Products.exponential_to_gap_concrete
#check Products.positive_to_uniform_concrete
#check Products.product_criterion_concrete
#check Products.variable_necessity
#check Products.variable_uniform
#check Products.variable_criterion

-- Finite distillation and paper statements with the implementation supplied.
#print axioms Qubits.Distill.Factor.sumBit
#print axioms Qubits.Distill.rayFactor
#print axioms Qubits.Distill.mm_tp
#print axioms Qubits.Distill.Trial.rho_seq
#print axioms Qubits.Distill.Trial.rho_batch
#print axioms Qubits.Distill.realize_path
#print axioms Qubits.Distill.leaf
#print axioms Qubits.Distill.Code.complete
#print axioms Qubits.Distill.Code.accepted
#print axioms Qubits.Distill.Code.polynomial
#print axioms Qubits.Distill.steane_step
#print axioms Qubits.Distill.tree
#print axioms Qubits.Distill.retries
#print axioms Qubits.Distill.finish_tp
#print axioms Qubits.Distill.finish_free
#print axioms Qubits.Distill.error
#print axioms Qubits.Distill.preserves
#print axioms Qubits.steane_implementation
#print axioms Qubits.finite_instrument
#print axioms Qubits.finite_preparation
#print axioms Qubits.hardness_equivalence
#print axioms Qubits.all_pure_of_fidelity
#print axioms Qubits.near_one_of_fidelity
#print axioms Products.positive_to_uniform_of_hard
#print axioms Products.product_criterion_of_hard
#print axioms Products.variable_uniform_of_hard
#print axioms Products.variable_criterion_of_hard
#check Qubits.steane_implementation
#check Qubits.finite_preparation
#check Qubits.hardness_equivalence
#check Qubits.all_pure_of_fidelity
#check Qubits.near_one_of_fidelity
#check Products.positive_to_uniform_of_hard
#check Products.product_criterion_of_hard
#check Products.variable_uniform_of_hard
#check Products.variable_criterion_of_hard

-- Uniform product estimates and the vanishing-gap upper bound.
#print axioms Products.uniform_for_gap
#print axioms Products.gap_at_scale
#print axioms Products.qubit_gap
#print axioms Products.uniform_rows
#print axioms Products.nonidentical_qubits
#print axioms Products.subexponential_of_mean_gap
#print axioms Products.variable_subexponential
#print Products.peak
#print Products.Subexponential
#check Products.qubit_gap
#check Products.uniform_rows
#check Products.nonidentical_qubits
#check Products.subexponential_of_mean_gap
#check Products.variable_subexponential

-- Exact CCZ concentration, including rejection outcomes and arbitrary repetitions.
#print axioms Qubits.Concentrate.projector
#print axioms Qubits.Concentrate.first_tp
#print axioms Qubits.Concentrate.first_success
#print axioms Qubits.Concentrate.decode_tp
#print axioms Qubits.Concentrate.projected
#print axioms Qubits.Concentrate.output
#print axioms Qubits.Concentrate.signal_mass
#print axioms Qubits.Concentrate.accepted
#print axioms Qubits.Concentrate.success_probability
#print axioms Qubits.Distill.Trial.refine_mass
#print axioms Qubits.Distill.Survivors.trim_norm
#print axioms Qubits.Distill.Survivors.trim_output
#print axioms Qubits.Distill.trim_free
#print axioms Qubits.Distill.Trial.repetitions
#print axioms Concentration.face_trials
#print axioms Concentration.face_ccz_of_fidelity
#print axioms Concentration.face_ccz_floor_of_fidelity
#check Qubits.Concentrate.accepted
#check Qubits.Concentrate.success_probability
#check Qubits.Distill.Trial.repetitions
#check Concentration.face_trials
#check Concentration.face_ccz_of_fidelity
#check Concentration.face_ccz_floor_of_fidelity

-- General exact concentration and the eight input reductions.
#print axioms Qubits.Concentrate.signal_sq
#print axioms Qubits.Concentrate.turn_bloch
#print axioms Qubits.Concentrate.exact_output
#print axioms Qubits.Concentrate.syndrome_sum
#print axioms Qubits.Concentrate.product_probability
#print axioms Qubits.Concentrate.probability_eq
#print axioms Qubits.Concentrate.gap_pos_iff
#print axioms Qubits.Concentrate.positive_iff
#print axioms Qubits.Distill.trim_free_blocks
#print axioms Qubits.Distill.Trial.block_repetitions
#print axioms Qubits.Concentrate.local_path
#print axioms Qubits.Concentrate.reduced_mass
#print axioms Qubits.Concentrate.reduced_output
#print axioms Concentration.qubit_trials
#print axioms Concentration.qubit_success_iff
#print axioms Concentration.qubit_ccz_bound
#print axioms Concentration.block_trials
#print Qubits.Concentrate.probability
#print Concentration.qubitSuccess
#check Qubits.Concentrate.exact_output
#check Qubits.Concentrate.probability_eq
#check Concentration.qubit_trials
#check Concentration.qubit_success_iff
#check Concentration.qubit_ccz_bound
#check Concentration.block_trials

-- One borrowed T suffices for all successes, including the empty transcript.
#print axioms Qubits.Catalysis.step_free
#print axioms Qubits.Catalysis.step_tp
#print axioms Qubits.Catalysis.step_output
#print axioms Qubits.Catalysis.chain
#print axioms Qubits.Catalysis.joint_norm
#print axioms Qubits.Catalysis.branch_rank
#print axioms Qubits.Catalysis.computational_half
#print axioms Qubits.Catalysis.ccz_from_half
#print axioms Qubits.Catalysis.from_exponent
#print axioms Qubits.Catalysis.of_hard
#print axioms Concentration.transfer_with_loss
#print axioms Concentration.rank_bound_with_loss
#print axioms Qubits.catalytic_rate
#print axioms Qubits.all_of_half_catalytic
#print axioms Qubits.hardness_equivalence_catalytic
#print Concentration.FidelityWithLoss
#check Qubits.Catalysis.step_output
#check Qubits.Catalysis.chain
#check Qubits.Catalysis.ccz_from_half
#check Qubits.Catalysis.from_exponent
#check Qubits.catalytic_rate
#check Qubits.all_of_half_catalytic
#check Qubits.hardness_equivalence_catalytic

-- Proposition 5, tensor powers and the overlap criteria.
#print axioms Qubits.independent_root_sq
#print axioms Qubits.transfer_of_overlap
#print axioms Qubits.finite_transfer_rank
#print axioms Qubits.finite_transfer
#print axioms Qubits.finite_transfer_uniform
#print axioms Qubits.parallel_transfer
#print axioms RankLE.copies
#print axioms Qubits.tensor_blocks
#print axioms Concentration.FidelityWithLoss.remove_loss
#print axioms Qubits.Catalysis.t_from_exponent
#print axioms Qubits.Catalysis.ccz_of_t_with_loss
#print axioms Qubits.Catalysis.ccz_of_t
#print axioms Qubits.Catalysis.ccz_from_exponent
#print axioms Qubits.rate_of_ccz
#print axioms Qubits.catalytic_rate_of_exponent
#print axioms Qubits.all_of_ccz_overlap
#print axioms Qubits.hardness_iff_ccz_overlap
#print axioms Qubits.hardness_iff_t_overlap
#print axioms Qubits.finite_transfer_of_exponent
#print axioms Qubits.t_overlap_of_fidelity
#print axioms Qubits.hard_of_t_fidelity
#print axioms Qubits.hard_of_ccz_fidelity
#print axioms Qubits.ccz_overlap_of_t_fidelity
#print axioms Qubits.face_catalytic_bound
#check Qubits.finite_transfer
#check Qubits.finite_transfer_uniform
#check Concentration.FidelityWithLoss.remove_loss
#check Qubits.Catalysis.ccz_of_t
#check Qubits.hardness_iff_t_overlap
#check Qubits.hardness_iff_ccz_overlap
#check Qubits.catalytic_rate_of_exponent
#check Qubits.finite_transfer_of_exponent
#check Qubits.ccz_overlap_of_t_fidelity
#check Qubits.face_catalytic_bound
