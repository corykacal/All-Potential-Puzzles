# Shared tools (all mm, z up)

```
S=lab/trapdoor-lantern/shared
python3 $S/check.py FOLDER                    # reads FOLDER/motion.json; exit 0 pass, 1 fail, 2 bad input
python3 $S/printability.py FOLDER_OR_STL ...  # STLs in PRINT pose
node    $S/render.mjs scene.json --out DIR    # PNGs / GIF
python3 $S/test.py                            # planted-fault tests for the two checkers (~20 s)
```
Add `--json out.json` to either checker for full results; `--help` lists thresholds.

## check.py: motion.json
STLs are in assembled coordinates: an unlisted part is at identity.
```json
{"parts": {"tray":"tray.stl", "slider":"slider.stl"},
 "states": [{"label":"in","poses":{}}, {"label":"out","poses":{"slider":{"t":[28,0,0]}}}],
 "sweeps": [{"label":"slide","from":"in","to":"out","steps":20}],
 "must_collide": [{"label":"end stop","from":"out","to":{"slider":{"t":[34,0,0]}},"steps":10,"by":["slider","tray"]}],
 "assembly": [{"part":"slider","direction":[0,0,-1],"distance":12}],
 "allow_contact": [["lid","tray"]], "min_clearance": 0.25}
```
- Pose: 4x4 row-major (translation in the last COLUMN), or `{"t","rz","about"}`: turn rz degrees about the point (default origin), then translate. Other axes: `{"t","axis":[x,y,z],"angle":deg,"about"}`. `rz` 0 to 360 is a real full turn; matrices take the shortest way.
- `from`/`to`: a state label or poses written inline.
- Sweeps: every pair at every sample; `steps` is raised until nothing moves over 0.5 mm per sample (`--max-step`).
- `must_collide` passes only if the start is clear, the move hits by at least 1 mm3 (`--min-block`), and, if `by` is given, that pair is the one hitting. Read `free_travel_mm`: that is the slop before the block.
- `assembly` is ordered. `direction` is the way the part travels INTO place. Parts not listed are there from the start; later parts are absent. Optional: `"state"` (default first), `"part":[...]` for a group, `"path":[{direction,distance},...]` for a bent route.
- Clearance: exact smallest gap of pairs that move relative to each other, at all states and 7 poses per sweep (`--gap-samples`). Parts that rest on each other read 0: model the gap, or list the pair in `allow_contact`.
- No sweeps, blocks or assembly in the file gives a WARN, not a pass. Read the warnings.

## printability.py
0.2 mm layers. Fails on: loose island, bridge > 12 mm, overhang > 15 mm2 or sticking out > 1.2 mm, wall < 1.2 mm, over 220 bed, tips over. Warns on: small overhang, floor < 0.8 mm, little bed contact.
Bridges need both ends on support. A hole in a ceiling (counterbore) is an overhang. `downfaces_gross_mm2` is the raw mesh figure including bridges.
Wall widths are ranges (`1.2-1.6`), measured in horizontal slices.

## Not checked
Layer adhesion, warping, friction, flex, elephant foot, real tolerances, and whether tilting or wiggling within the slop gets past a block. Sweeps are sampled: overlap shallower than about half a step can hide. These need a print.

## render.mjs: scene.json
```
node $S/render.mjs $S/demo/scene.json --out /tmp/out    # worked example
node $S/render.mjs FOLDER --out /tmp/out                # no scene: auto colours, one still.png
```
```json
{"dir":".", "motion":"motion.json",
 "parts":{"tray":"#2b3140", "slider":{"color":"#f4b928","opacity":1,"roughness":0.38,"clip":{"normal":[0,1,0],"offset":15}}},
 "size":[1600,1000], "samples":64, "background":["#fbfaf7","#cfd3da"], "edges":false,
 "camera":{"azimuth":-30,"elevation":36,"fov":24,"zoom":1},
 "shots":[{"name":"hero","state":"in"}, {"name":"top","state":"out","camera":{"azimuth":0,"elevation":89},"hide":["lid"]}],
 "animation":{"states":["in","out","in"],"steps":12,"hold":4,"fps":20,"format":"gif","size":[800,560],"samples":20,"orbit":0}}
```
- `dir` and `motion` are relative to the scene file. Parts and states come from `dir/motion.json` if present; `state` is a label or inline poses, same meaning as in check.py. Extra `states` may go in the scene.
- Azimuth 0 looks from the south (-y), positive moves the camera toward +x. The camera frames the visible parts; `target` overrides the centre.
- `clip` is a real capped section: keeps the side where point.normal >= offset, in the part's own coordinates.
- `hide`, `background`, `edges`, `ground:false`, `samples` also work per shot. `format`: gif, apng, mp4, frames, or a list.
- Drafts: `--size 800x550 --samples 16`. Also `--only NAME`, `--no-anim`. A 1600x1000 still takes about 8 s, a 34-frame GIF 20-40 s.
- Rendering does not check anything: overlapping parts render happily. Run check.py.
