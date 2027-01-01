"""Check the station, gate, and travel budget lemmas with Lean 4.12 in memory.

Modules are checked from source, joining dependent proofs in memory
and appending #print axioms. We allow only
the standard logical axioms for the listed conclusions.
"""
import argparse
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LOCAL = ROOT / '.puzzle_check' / 'bin' / 'lean.exe'
CLAIMS = {
    'ShortWords': ('Group.inv_only', 'Group.inv_id', 'Group.inv_mul', 'Group.right_cancel',
                   'Group.prefix_step', 'forced_identity', 'binary_solution', 'short_iff', 'covers',
                   'search_correct', 'prefix_count', 'emit_short', 'all_cons', 'emit_correct', 'output_short',
                   'output_iff', 'triples_iff', 'Group.inv_inv', 'Group.embed_mul', 'Group.embed_inv',
                   'Group.embed_word', 'Group.trivial_comm', 'Group.toggles', 'Group.toggle_square',
                   'Group.comm_two_iff', 'eval_append', 'run_append', 'run_inverse', 'run_embedded',
                   'run_lift', 'equation_iff', 'reduced_laws', 'reduction_iff', 'positive_short', 'emit_map',
                   'output_map', 'positive_sat', 'assign_values', 'compiler_iff', 'full_alphabet',
                   'positive_reduction', 'run_hom', 'presented_reduction'),
    'TorsionCounts': ('excess', 'order_two', 'six_complete', 'ten_faces', 'seven', 'exceptional',
                      'common_apex', 'order_three', 'signed_split', 'band_bounds', 'tight_split',
                      'color_bound', 'no_small_split', 'order_four', 'overlap_count', 'binary_unique',
                      'tight_three', 'tight_four'),
    'TorsionCircuit': ('killed_even', 'odd_or_zero', 'coefficient', 'witness', 'four_iff', 'no_free',
                       'charge_range', 'range', 'shape', 'single_bit', 'triple_iff', 'common_tag',
                       'circuit_iff', 'elementary', 'four_occurrences'),
    'RoofGates': ('retreat_nonneg', 'accounting', 'direct', 'via', 'refinement',
                  'fee_nonneg', 'visit_cost', 'total_mono', 'ordered_lower', 'ideal_heights',
                  'lift_zero', 'fixed_progress', 'local_price', 'simultaneous', 'pays',
                  'roof_bound', 'with_reversals', 'budget', 'backtracking', 'pair_drop',
                  'bracket', 'sampled_mark', 'four_times', 'mark_inside', 'band_order',
                  'mark_order', 'between_marks', 'average_bracket', 'aligned_after', 'aligned_distinct',
                  'route_trace', 'route_hits', 'route_finish', 'route_cost', 'affordable_iff',
                  'clip_split', 'clamp_cost', 'peak_nonneg', 'profile_at', 'profile_cost',
                  'profile_optimal', 'mark_boundaries', 'mark_price', 'progress_le', 'clearance',
                  'vertical_mark'),
    'TowerProduct': ('Energy', 'End', 'Inside', 'energy_score', 'Score',
                     'Score', 'long_score', 'loss_le', 'Verified', 'Verified',
                     'Verified', 'product', 'zero_iff', 'tower_totals', 'Tight',
                     'Tight', 'sharp', 'tower_tight', 'Score', 'Score',
                     'Score', 'Score', 'padding', 'stability', 'global_bound',
                     'equality_iff', 'verify_three', 'mixed_bound', 'mixed_equality', 'Language.both_orders',
                     'Language.swap_closed', 'Language.determine_ends', 'Language.three_counts', 'Language.saturated_six', 'Language.all_permutations',
                     'Language.three_segment', 'strict_mixed', 'assemble', 'frontier', 'seven_commands'),
    'SharedPrecision': ('refl', 'zero_add', 'cancel_left', 'plus', 'grow',
                        'sum_nonneg', 'double_le', 'double_add', 'sum_const', 'sum_mono',
                        'sum_zero', 'sum_nonnegative', 'in_sum', 'sum_twice', 'times_add',
                        'times_plus', 'times_mul', 'times_nonneg', 'times_le', 'enough',
                        'Row.residual_eq', 'Row.pass_residual', 'Row.reject_residual', 'Row.step', 'Row.residual_nonneg',
                        'Row.iterate', 'Row.spread', 'Row.necessary', 'level_le', 'factor_le',
                        'factor_pos', 'design_box', 'residual_filled', 'match_eq', 'pair_eq',
                        'design_margins', 'sharp', 'chosen_nonneg', 'allowed_sum', 'subset_pass',
                        'upper_only', 'subset_fail', 'shifted', 'pass_open', 'fail_open',
                        'subset_iff', 'stable', 'center', 'closed_margins', 'robust_iff',
                        'times_mono', 'times_cancel', 'maximum', 'saturated', 'forced_cap',
                        'int_times', 'integer_test', 'one_tick', 'four_labels'),
    'FourSettings': ('Square.Extension.no_ab', 'Square.Extension.no_ba', 'Square.Extension.no_cd', 'Square.Extension.adjustment', 'Square.Extension.inverse',
                     'Square.route_preserves', 'Square.route_comp', 'Square.all_tied', 'Square.zero_iff', 'Square.scalar_forces',
                     'Square.one_forces', 'Square.two_lower', 'Square.one_upper', 'Square.one_exact', 'Square.two_upper',
                     'Square.two_exact', 'Square.separated', 'Square.raised', 'Square.different', 'Square.tied_tops',
                     'Square.binary_lower', 'Square.three_upper', 'Square.four_upper', 'Square.three_iff', 'Square.four_exact',
                     'Square.mixed_forces', 'Square.mixed_iff', 'Square.zero_exact', 'Square.one_both', 'Square.ranked',
                     'set_adjustable', 'four_needed', 'Twist.inject', 'Twist.noninvertible', 'Twist.return_map',
                     'Twist.generator', 'Twist.untwisted', 'Twist.twisted', 'Twist.one_iff', 'Square.loose_obstruction',
                     'Square.loose_scalar', 'Square.loose_binary', 'Twist.central', 'Twist.modulo_conjugacy'),
    'TowerNorm': ('weighted', 'cauchy', 'diagonal', 'full_common', 'cross_bound',
                  'extend', 'gram_bound', 'no_full', 'full_bound', 'full_large',
                  'full_small', 'norm_bound', 'fifth_root', 'margin', 'transfer',
                  'endpoint_margin', 'endpoints', 'three_margin'),
    'StableRows': ('error_iff', 'nominal_safe', 'horizontal_error', 'integral_test', 'threshold',
                   'mass_margin', 'retained', 'normalized', 'charge_bounds', 'extract',
                   'face_slack', 'region_face', 'simplex_box', 'simplex_slack', 'simplex_region',
                   'uniform_data', 'canonical_activation', 'canonical_payment', 'uniform_trim', 'supports_iff',
                   'face_transfer', 'stable_transfer', 'same_supports', 'endpoints', 'blend_mass',
                   'blend_box', 'blend_enough', 'blend_simplex', 'trim_rule', 'blend_activation',
                   'blend_paid', 'segment', 'support_shrinks', 'segment_on_face', 'settings_box',
                   'horizontal_iff', 'peaks_exact', 'signed_samples', 'witness_exact', 'projection_lower',
                   'projection_paid', 'canonical_samples', 'canonical_cost', 'canonical_iff', 'observe_region',
                   'observe_face', 'realize', 'observations_iff', 'tent_variation', 'weighted_tent',
                   'full_face', 'levels_support', 'levels_capacity', 'levels_activation', 'levels_cost',
                   'levels_slack', 'levels_region', 'flags_iff', 'activation_affine', 'boundary_supports',
                   'charge_affine', 'boundary_region', 'stratum_segment', 'stratum_convex', 'boundary_test',
                   'probe_iff', 'strict_levels', 'shared_levels', 'sharp_error', 'actual_supports',
                   'perturbed_supports'),
    'AxisGraph': ('bounds', 'connector_test', 'bridge_test', 'pair', 'no_triangle',
                  'exact_faces', 'row_margin', 'horizontal_margin', 'dial_order', 'stable_faces',
                  'permanent_loss', 'bridge_leak', 'delayed_exact', 'one_row_obstruction', 'Compact.formula',
                  'Compact.bounds', 'Compact.pair_iff', 'Compact.compact_faces', 'Compact.compact_stable', 'Compact.fixed_boundary',
                  'Compact.forced_gap', 'Compact.minimum', 'Compact.attains', 'Compact.rigid_heights'),
    'SlidingMaximum': ('Window.overlap', 'Window.later', 'Gauge.rise', 'Gauge.fall', 'Gauge.transfer',
                       'Gauge.credits', 'Gauge.partition', 'Gauge.all_partitions', 'Gauge.total_variation', 'Gauge.finite',
                       'advancing', 'sliding', 'initial', 'terminal', 'commute',
                       'corridor', 'compose', 'sorted', 'projected', 'wider',
                       'integer_tv', 'integer_projection'),
    'FlatLattice': ('eval_odd', 'eval_zero', 'eval_append', 'eval_plus', 'plus_cancel',
                    'sums_length', 'sums_vanish', 'separation', 'test_iff_covers', 'first_span',
                    'table_bound', 'span_bound', 'rank_bound', 'dual_exists', 'eval_coordinates',
                    'eval_combine', 'test_rebase', 'minimum_laminar', 'kernel_flat', 'principal_flat',
                    'flat_separate', 'flat_iff_generated', 'top_bound', 'le_top', 'flip_lt',
                    'embedding_test', 'test_embedding', 'strict_refinement', 'enumerate', 'embedding_iff_orders',
                    'unit_mask', 'mask_transport', 'eval_rebuild', 'linear_mask', 'test_iff_linear',
                    'unique_expansion', 'test_original', 'leads_exist', 'embedding_bound', 'rank_embedding_iff'),
    'MeterProduct': ('total_append', 'score_append', 'score_le', 'all_in', 'none_in',
                     'loses', 'apart', 'picked', 'pick_score', 'omitted',
                     'assigned', 'nested', 'comparable', 'outweigh', 'threshold',
                     'block_floor', 'span_lower', 'required', 'label_mem', 'filtered_shorter',
                     'prune', 'detents_lower', 'least_ticks', 'constant_sum', 'total_le',
                     'rigidity', 'evaluate', 'exact_ticks', 'unique_minimum', 'stops_count',
                     'enlarge', 'construct', 'feasible_iff', 'earlier', 'first_absent',
                     'program', 'forced_cut', 'exact_positions', 'ordered', 'example_row',
                     'four_chain', 'five_chain'),
    'FlatOrders': ('single', 'pair', 'positive_first', 'coordinate', 'pair_forces',
                   'necessary', 'uncovered', 'descent', 'strict_size', 'distinct',
                   'sufficient', 'basis_leads', 'characterization', 'short_upgrade',
                   'same_rows'),
    'ProbeTips': ('zeroPlus', 'magZero', 'signPlus', 'signTwice', 'magSign', 'signUpper', 'oct_yz',
                  'oct_z', 'oct_tips', 'recover', 'recover_z', 'recover_y', 'recover_x',
                  'six_suffice', 'center_test', 'housing_bounds', 'body_iff', 'oct_iff',
                  'configuration', 'paths', 'integer_iff', 'point_assoc', 'shuffle', 'fits_sum',
                  'sum_tips', 'oct_sum', 'clearance', 'int_clearance', 'six_shifts', 'map_fit',
                  'ordinary_iff', 'Cube.regular', 'Cube.unit_tip', 'Cube.in_cube',
                  'Cube.irredundant', 'Cube.missing'),
    'ProjectionTrim': ('total_add', 'total_mul', 'total_const', 'total_le', 'saturated',
                       'force_settings', 'slot_price', 'meter_formula', 'retained_mass',
                       'trim_normal', 'support_cost', 'extract_face', 'face_paid', 'segment_start',
                       'segment_finish', 'segment_normal', 'segment_support', 'segment_face',
                       'segment_bump', 'segment_paid', 'projection_law', 'projection_iff',
                       'nonempty_support', 'region_face', 'uniform_realization', 'region_segment',
                       'region_iff', 'canonical_caps'),
    'BlockMinimum': ('run_agrees', 'count_agrees', 'plan_agrees', 'feasible_agrees', 'design_spec',
                     'attain', 'minimum', 'Sink.pooled', 'Sink.dead', 'Sink.exact_count',
                     'recognizer_minimum'),
    'BlockSize': ('words_mem', 'words_nodup', 'words_length', 'run_append', 'winners_nodup',
                  'winners_mem', 'explicit_count', 'capacity', 'positive', 'hits_single', 'join',
                  'join_hits', 'live_exists', 'layer_distance', 'disjoint_layers',
                  'before_not_goal', 'prepend', 'factor', 'cut_count', 'split_shortest',
                  'lift_left', 'lift_right', 'wide_layer', 'wide_list', 'width_iff', 'one_block',
                  'combine', 'combine_feasible', 'unsplit', 'splice', 'decompose', 'fit_in_list',
                  'live_certificate', 'live_lower', 'width_pos', 'plan_size', 'candidate_iff',
                  'plans_iff', 'improve_spec', 'optimum', 'minimum_formula', 'minimum_lower',
                  'machine_lower', 'recognizer_lower', 'nine_minimum', 'length_trade',
                  'length_tie', 'twos_spec', 'zero_cost', 'baseline_iff', 'prime_size',
                  'every_state_live', 'padding'),
    'BlockBuild': ('run_append', 'witness', 'Board.count_until', 'Board.exact_count',
                   'Board.no_shorter', 'Board.finish', 'Board.recover', 'Board.travel',
                   'Board.live_width', 'Board.val_map', 'Board.nodup_inr', 'Board.nodup_join',
                   'Board.one_size', 'Board.pair_size', 'Board.half_split',
                   'Board.Layer.choose_total', 'Board.block_spec', 'Board.pad_spec', 'width_spec',
                   'compose_spec', 'build_spec', 'upper', 'direct_feasible', 'prescribed',
                   'three_width', 'nine_plan', 'seven_states'),
    'ClockGap': ('offset', 'gap', 'worst_gap', 'unique', 'packing', 'omission_lower',
                 'omission_upper', 'target_offsets', 'target_pads', 'target_center', 'witness',
                 'witness_nonhome', 'witness_gap', 'd_injective', 'unique_optimum', 'last_pad',
                 'family_gap', 'full_price', 'scan_start', 'scan_sound'),
    'IntegerPenalty': ('recurrence', 'positive_branch', 'negative_branch', 'local_bound',
                       'mistakes_mono', 'slacks_mono', 'defect_mono', 'defect_nonneg', 'telescope',
                       'terminal', 'weighted_prefix', 'uniform', 'prefix_loss', 'exact_prefix',
                       'perfect_sum', 'perfect_attains', 'decay', 'growth', 'plain_formula',
                       'plain_fits', 'beats_tail', 'integer_split', 'previous_fails', 'grows',
                       'eventually', 'movement_identity', 'credit_bound', 'gain_bound',
                       'full_width', 'movement_split', 'zero_valid', 'sharp'),
    'IntegerPenalty': ('recurrence', 'positive_branch', 'negative_branch', 'local_bound',
                       'mistakes_mono', 'slacks_mono', 'defect_mono', 'defect_nonneg', 'telescope',
                       'terminal', 'weighted_prefix', 'uniform', 'prefix_loss', 'exact_prefix',
                       'perfect_sum', 'perfect_attains', 'decay', 'growth', 'plain_formula',
                       'plain_fits', 'beats_tail', 'integer_split', 'previous_fails', 'grows',
                       'eventually', 'movement_identity', 'credit_bound', 'gain_bound',
                       'full_width', 'movement_split', 'zero_valid', 'sharp'),
    'TiltRuns': ('splice', 'splice_length', 'splice_interior', 'common_source', 'horizon_order',
                 'return_rectangle', 'horizon_cover', 'return_cover', 'distinct_targets',
                 'arc_bound', 'binary', 'two_stars', 'one_star'),
    'FiveSurvival': ('Model.add_zero', 'Model.add_le', 'Model.add_nonneg', 'Model.positive',
                     'Model.mix_dot', 'Model.eval_add', 'Model.eval_const', 'Model.eval_amp',
                     'Model.projected', 'Model.split', 'Model.eval_action', 'Model.projection',
                     'Model.valid_source', 'Model.minimize', 'Model.valid_mix', 'Model.simplex',
                     'Model.hidden', 'Model.charge_bounds', 'Model.code_bounds', 'Model.baseline',
                     'Model.read_mix', 'Model.filled', 'Model.box_full', 'Model.bound_of_rows',
                     'Model.bound_mix', 'Model.forward', 'Model.levels', 'Model.bounds_high',
                     'Model.properties', 'Model.safe_full', 'Model.blocked', 'Model.realize',
                     'Model.trace', 'Model.obstruction', 'Model.backwards', 'Model.construct',
                     'Model.unrestricted', 'Model.every_length', 'Model.first_failure'),
    'Survival': ('Scale.affine', 'Scale.commute', 'System.best_spec', 'System.compare',
                 'System.tight', 'System.endpoints', 'System.forward', 'System.backward',
                 'System.bounds', 'System.construct', 'System.finite_test', 'System.obstruction',
                 'System.first_failure', 'System.every_length'),
    'OrbitTrace': ('System.trace_prefix', 'System.forward', 'System.backward', 'System.decode',
                   'System.read_block', 'System.report_iff', 'spell_reduced', 'spell_length',
                   'even_copies', 'System.repeated', 'System.equivalence', 'System.length_iff',
                   'System.solve', 'System.unique_fill', 'System.solved_length',
                   'System.solved_repetitions', 'System.discount', 'System.source_length'),
    'OrbitPath': ('sink_bound', 'visit_margin', 'edge_bound', 'no_input', 'global_margin',
                  'minimum_iff', 'scan_message', 'sweep_follows', 'sweep_feasible',
                  'sweep_admitted', 'global_forcing', 'sweep_unique', 'test_saving',
                  'path_savings', 'shared_optimum'),
    'FoldBound': ('nonneg', 'vanishes', 'triangle', 'balance', 'mass_bound', 'one_step', 'switch',
                  'telescope', 'propagate', 'error_bounds', 'other_nonneg', 'half_bound', 'center',
                  'odd_bound', 'even_bound', 'orbit_half', 'orbit_odd', 'orbit_even',
                  'tag_feasible', 'tag_step', 'tag_bound', 'tag_attain', 'opposite',
                  'tag_even_bound', 'tag_even_attain', 'from_map', 'control', 'odd_optimum',
                  'even_optimum', 'physical_reset', 'physical_change'),
    'ResetPrice': ('valid_runs', 'bill_le', 'bill_eq', 'copies_reduced', 'copies_runs',
                   'copies_bill', 'copies_length', 'copies_odd', 'unbounded_gap', 'split_zero',
                   'layers', 'reset_lower', 'reset_attained'),
    'OrbitTransfer': ('amplify', 'separate', 'integer_window', 'tally_length', 'tally_mono',
                      'tally_strict', 'inclusion', 'count_window', 'count_iff', 'paired_window',
                      'bounded_iff', 'cost_iff', 'named_iff', 'anonymous_iff', 'eventual_iff',
                      'deterministic', 'compose_decider', 'transfer', 'shift_runs', 'keep_input',
                      'no_cutoff', 'no_length_bound', 'no_budget_bound'),
    'ResidualTest': ('History.accepted', 'common_suffix', 'conflict', 'Certificate.sound',
                     'representatives', 'criterion', 'short_history', 'bounded', 'counterexample',
                     'alphabet_bound', 'two_depth', 'two_layer_bound', 'Scheme.trial_game',
                     'Scheme.trial_length', 'Scheme.sparse', 'Scheme.unique_parent', 'sparse_tree',
                     'budgets'),
    'SignedRounding': ('zero', 'negate', 'monotone', 'translate', 'exact_integer', 'preserve',
                       'signed_eq', 'threshold', 'error_bound', 'exact_half', 'unbiased',
                       'expected_gap', 'expected_cost', 'rail_cost', 'no_increase', 'half_sum',
                       'half_cost', 'grid_iff', 'sharp_witness', 'sharp_denominator', 'sharp_iff'),
    'OrbitForce': ('overlap_identity', 'dist_zero', 'push_mass', 'push_nonneg', 'push_dist',
                   'port_change', 'score_change', 'test_change', 'Reward.change', 'difference',
                   'margin', 'forced', 'clamp', 'clamp_active'),
    'Docking': ('criterion', 'countProduct', 'countSum'),
    'StationMemory': ('matchingMinimum', 'guessMinimum', 'deterministicMinimum'),
    'DockRank': ('rectangle', 'marked_bound', 'sharp', 'five_three', 'selected_only'),
    'GateTransport': ('matching', 'census', 'histogram'),
    'SliderRecovery': ('survive', 'samples', 'recovery', 'sharp'),
    'FilteredDiagram': ('Diagram.retract_section', 'Diagram.natural_map', 'Diagram.prism',
                        'Prices.mixture_ok', 'Diagram.trimmed_projection', 'Diagram.binary_encodes'),
    'PeakRecovery': ('recovery', 'replacement_cost', 'normalize', 'replace', 'canonical',
                     'refined', 'refined_normalize', 'refined_replace', 'sharp_cutoff'),
    'ResourceDimension': ('principal_embedding', 'sharp', 'terminal_sharp', 'dedicated_sharp'),
    'ForkGap': ('no_two_axes', 'Pointed.three_exact', 'Pointed.table', 'Pointed.intervals',
                'Pointed.Diagram.agrees', 'Pointed.Diagram.commutes', 'Pointed.move_comp'),
    'ForkBound': ('Layout.one_more', 'Plane.consecutive', 'Plane.three_axes', 'Layout.preserve',
                  'Layout.strictly_left', 'Layout.new_last', 'Layout.old_last', 'Diagram.agrees',
                  'Diagram.identity', 'Diagram.commutes', 'Complex.simplicial'),
    'ReturnWords': ('Meter.cancel', 'Reduces.cheaper', 'normal_game', 'normal_fits', 'unique',
                    'Meter.recover', 'Meter.all_words', 'Meter.peel', 'Meter.freedom', 'classify',
                    'Meter.calibrate', 'Meter.compensation_strict', 'compensate_axes', 'frontier',
                    'Handle.cut_criterion', 'Handle.physical_frontier', 'Handle.exact_independence'),
    'BoxReadings': ('minimum', 'high_minus_bridges', 'simultaneous', 'coarea', 'slider_optimal',
                    'slider_cost', 'Table.adjacent', 'Table.layer_bridges', 'Table.recover',
                    'accounting', 'calibration', 'bounded_tests', 'box_optimal', 'Example.fifth'),
    'RailPairs': ('probes', 'extrapolate', 'same_readings', 'Readings.coefficients',
                  'Readings.inverse', 'Readings.feasible', 'Readings.half_units',
                  'Readings.endpoint_test', 'joint_shape', 'unique_corner', 'Example.attained',
                  'Example.unattained', 'Example.approach', 'Example.need_half'),
}
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}


def check(lean, module, claims):
    source = (ROOT / 'proofs' / (module + '.lean')).read_bytes()
    if module == 'StableRows':
        source = (ROOT / 'proofs' / 'ProjectionTrim.lean').read_bytes() + b'\n' + source
    if module == 'FlatLattice':
        source = (ROOT / 'proofs' / 'FlatOrders.lean').read_bytes() + b'\n' + source
    if module == 'BlockMinimum':
        size = (ROOT / 'proofs' / 'BlockSize.lean').read_bytes()
        build = (ROOT / 'proofs' / 'BlockBuild.lean').read_bytes().replace(b'\r\n', b'\n')
        source = b'\n'.join([size, build.removeprefix(b'prelude\nimport Init\n'), source])
    if module == 'FiveSurvival':
        source = (ROOT / 'proofs' / 'Survival.lean').read_bytes() + b'\n' + source
    if module == 'OrbitPath':
        source = (ROOT / 'proofs' / 'OrbitForce.lean').read_bytes() + b'\n' + source
    names = [f'{module}.{claim}' for claim in claims]
    queries = ''.join(f'\n#print axioms {name}\n' for name in names)
    run = subprocess.run([lean, '-j1', '--stdin'], cwd=ROOT, input=source + queries.encode(),
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = run.stdout.decode('utf-8')
    print(output, end='')
    if run.returncode:
        raise SystemExit(run.returncode)
    for name in names:
        prefix = rf"'{re.escape(name)}' "
        match = re.search(prefix + r'(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])',
                          output)
        if not match:
            raise SystemExit(f'Missing dependency report for {name}')
        unexpected = {a.strip() for a in (match[1] or '').split(',') if a.strip()} - STANDARD
        if unexpected:
            raise SystemExit(f'Unexpected axioms for {name} {sorted(unexpected)}')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean', default=str(LOCAL) if LOCAL.is_file() else shutil.which('lean'))
    args = p.parse_args()
    if not args.lean:
        p.error('Specify Lean 4.12 with --lean')
    for module, claims in CLAIMS.items():
        check(args.lean, module, claims)
    print(sum(map(len, CLAIMS.values())), 'conclusions checked')
