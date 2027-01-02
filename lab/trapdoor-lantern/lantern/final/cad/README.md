# Gemfall lantern: printable parts

11 printed parts + one 16 mm glass marble, no glue, no hardware, about 91 mm foot and 190 mm tall. Checked on ONE board: variant_c seed1_medium.

## Run
```
L=../../variant_c/layouts/seed1_medium.json; O=out/seed1_medium; S=../../../shared
node build.js $L $O                                   # stl/ (assembled), print/ (bed pose), rest|moves|build.json (23 s)
for p in rest moves build; do python3 $S/check.py $O/stl --motion $O/stl/$p.json --quiet; done
python3 $S/printability.py $O/print                   # 75 s
python3 gem_check.py $O/stl $L                        # marble, from the STLs
node mech.js                                          # springs
node scene.js $L $O; node $S/render.mjs $O/stl/scene.json --out renders; node $S/render.mjs $O/stl/mono.json --out renders
```
`dims.js` holds every dimension. `one.js` rebuilds single parts. All parts are layout-dependent only through teeth, rims, pockets, door and chimney bearing.

## Computer-checked (seed1_medium)
- check.py: rest 115/115, moves 170/170 (every solution click, every fall, 48 different blocked moves and bar stops), build 24/24 (assembly order). Smallest gap between free moving pairs is at least 0.25 mm.
- printability.py: 11/11, no supports, longest bridge 10.8 mm, thinnest wall 1.2-1.6 mm.
- Marble (16 mm): begins to sink 30 deg before a click and has fallen through by 9.5 deg before it (15.6 mm: 11, 16.3 mm: 8). Exit 11.5.
- It can still be pinched: if the wheel is turned BACK from 10-11.5 deg before the click, friction 0.3 would hold it. Turning on to the click always frees it.
- Upside down it can climb back a floor only within 5 deg of a legal alignment.

## Calculated, not tested
- Wheel leaf 0.7% strain, about 1.1 N at the rim, pulls home within 14 deg. Bar tongue 0.45%, 4.2 N to click, holds 1.5 N (PETG 1.1) against a 0.11 N bar. Ring latch 0.5%. Core arms 1.0% once, 0.4% at the roof. Gate finger 0.2%, across the layers.

## Changed since the first draft
- Pitch 21 to 24 mm, bar click 7 to 8 mm (stroke 16): marble and floor holes are seen from higher up.
- Cheeks stop 5.6 mm above the floor below; fins under each disc. Before, an upside-down lantern let the marble leave its pocket and fall out between the bars.
- Roof on a 44 deg cone with pointed openings over the bar heads.

## Open
1. All levels and the new layouts from ../logic; full audit of all 216 wheel/bar crossings against the rule table.
2. Door and cup in their own colour (separate part held by the click ring). Now they are slate like the base and easy to miss.
3. Thumb pads on the bars: only flush rungs now.
4. Snap arms in the ring handle look blocky. Leaf slits show as dark lines on the floors.
5. A print.
