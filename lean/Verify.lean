module

import LiftedGhzCubes

/-!
# Guarded Axiom Audit (`Verify.lean`)

Verifies that every exported theorem in `LiftedGhzCubes` depends only on Lean's standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorry`, zero `native_decide`,
and zero non-standard axioms.
-/

/-- info: 'LiftedGhzCubes.maskSum_false' depends on axioms: [propext] -/
#guard_msgs in #print axioms LiftedGhzCubes.maskSum_false

/-- info: 'LiftedGhzCubes.maskSum_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms LiftedGhzCubes.maskSum_congr

/-- info: 'LiftedGhzCubes.maskSum_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.maskSum_add_eq

/-- info: 'LiftedGhzCubes.cubeVal_add_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.cubeVal_add_exact

/-- info: 'LiftedGhzCubes.z4_cube_symmDiff_mod2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.z4_cube_symmDiff_mod2

/-- info: 'LiftedGhzCubes.z4_cube_inter_twice_mod4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.z4_cube_inter_twice_mod4

/-- info: 'LiftedGhzCubes.z4_two_mul_eq_iff_mod2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.z4_two_mul_eq_iff_mod2

/-- info: 'LiftedGhzCubes.z4_disjoint_masks_parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.z4_disjoint_masks_parallelogram

/-- info: 'LiftedGhzCubes.bitMask_top_two_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.bitMask_top_two_disjoint

/-- info: 'LiftedGhzCubes.bitMask_top_two_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.bitMask_top_two_nonempty

/-- info: 'LiftedGhzCubes.pigeonhole_disjoint_mask_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.pigeonhole_disjoint_mask_sharpness

/-- info: 'LiftedGhzCubes.e2_from_q7_capacity_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.e2_from_q7_capacity_bound

/-- info: 'LiftedGhzCubes.e2_from_sheared_e3_cauchy_schwarz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.e2_from_sheared_e3_cauchy_schwarz

/-- info: 'LiftedGhzCubes.crossover_threshold_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.crossover_threshold_exact

/-- info: 'LiftedGhzCubes.saving_at_three_halves_n_and_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.saving_at_three_halves_n_and_slope

/-- info: 'LiftedGhzCubes.full_section_recovers_eight_thirds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.full_section_recovers_eight_thirds

/-- info: 'LiftedGhzCubes.bool_cube_1d_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.bool_cube_1d_iff

/-- info: 'LiftedGhzCubes.endpoint_bool_cube_matches_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.endpoint_bool_cube_matches_trivial

/-- info: 'LiftedGhzCubes.slice_pair_inter_T_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.slice_pair_inter_T_singleton

/-- info: 'LiftedGhzCubes.slice_disjoint_from_slice_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.slice_disjoint_from_slice_dir

/-- info: 'LiftedGhzCubes.e8_from_sheared_q7_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.e8_from_sheared_q7_capacity

/-- info: 'LiftedGhzCubes.holder_step_saving_c6_one_shot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.holder_step_saving_c6_one_shot

/-- info: 'LiftedGhzCubes.moment_recurrence_6j_algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.moment_recurrence_6j_algebra

/-- info: 'LiftedGhzCubes.moment_step1_c6_44217_11072' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.moment_step1_c6_44217_11072

/-- info: 'LiftedGhzCubes.elementary_4j_list_algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.elementary_4j_list_algebra

/-- info: 'LiftedGhzCubes.moment_recurrence_4j_algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LiftedGhzCubes.moment_recurrence_4j_algebra
