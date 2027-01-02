# Corrections to the first half of the published results

**The changes to existing files are now part of `../merged.patch`.** The older patch that this page calls `changes.patch` is kept as `../raw/old_patches/cites2.patch`. It was made for an older commit.

The first 87 entries of `index/known.md` were compared with the papers. Five were wrong, five left out a condition, 28 took less than the paper gives, 32 were right, and 17 could not be opened. Nothing proved in the repository rests on a wrong sentence.

| File | Status |
|---|---|
| `changes.patch` | written against commit 75584c7; changes the five files below |
| `index/known.md` | 55 entries corrected or completed, all between `solution_graphs` and `finitely_many_maps` |
| `research/universal/universal_puzzle_prior.md` | Theorems 5.8 to 5.16 of the gizmo paper are now read, and the remark that they could not be read is gone |
| `research/universal/knot_cube.md` | the sentence "We do not know whether every graph itself ..." now names Kobayashi's report, and so does the section on prior work |
| `research/universal/compact_machine_prior.md` | one line on the 2-toggle |
| `research/background/motion.md` | two lines on the size of a small enough gap |

No index needs a new row. Another set of corrections may change the `cite` lines of the same entries. This patch changes one `cite` line only, that of `tree_shadow_knots`.

## By class

- **Wrong:** `unary_planning` (a lower bound that is an upper bound), `cat0_planning` (simply connected was missing), `simple_curve_linkages` (collisions of straight bars are found, not avoided), `tilt_many_tiles` (one domino is needed), `reversible_zero_player` (tracks do cross, inside one module).
- **A condition was missing:** `gadget_reset_hardness`, `two_state_toggles`, `input_output_gadgets`, `noncrossing_linkages`, `shortest_path_switches`.
- **The paper gives more:** `motion_gadgets`, `tree_shadow_knots`, `solution_topology`, `solution_graphs`, `two_variable_systems`, `encoding_counts`, `fewer_contacts`, `borrowed_symbols`, `tree_products`, `partial_polymorphisms`, `median_contacts`, `curve_shadows`, `arc_index`, `finitely_many_maps`, `common_hinged_dissection`, `linkage_in_a_room`, `two_axis_rotations`, `concurrent_programs`, `few_rectangles`, `cyclic_shifts`, `unit_robots`, `cube_diameter`, `response_graphs`, `reversible_elements`, `interacting_tunnels`, `token_swapping`, `narrow_reconfiguration`, `hemisphere_shuffling`.
- **Not opened, entry left as it was:** `quillen_fibre`, `pair_expressiveness`, `conditional_locking`, `soft_hidden`, `pair_shape_synthesis`, `sketch_to_shapes`, `string_graphs`, `cube_complexes_from_local_moves`, `tilt_one_step`, `masterkey_hardness`, `friction_machines`, `wiping_out`, `scene_groups`, `trace_models`, `three_page_books`, `jumbling_solids`, `finite_motion_map`.
- **Right:** the other 32. Some got a theorem number.

## Weak points

- `hidden_variables`, the first paper of `unary_planning` and Kobayashi's report were read through a digest. Kobayashi's proof was not checked step by step.
- Within entries counted as read, the papers of Kawamura, Jerrum and Wilson, and the second paper of `smallest_blocks`, were not opened in full.
- Two remarks are ours and not in a paper: six passages for each move in the 2-toggle construction, and that the 2-toggle should also be enough in the plane.

## Check

~~~sh
git apply --check changes.patch
git apply changes.patch
python3 -B lab/index.py --check
python3 -B lab/catalog.py --check
~~~
