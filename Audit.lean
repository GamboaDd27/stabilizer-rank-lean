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
