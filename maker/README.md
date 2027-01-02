# Puzzle Research Kit

**[Download the kit](https://github.com/corykacal/All-Potential-Puzzles/raw/refs/heads/main/downloads/Puzzle-Research-Kit.zip)** and extract it. Open **Puzzle Research Kit.html** in a modern browser. Everything needed to generate the models is inside the HTML. No account, network, runtime installation or AI subscription is needed.

If you already have the source repository, open [index.html](index.html) directly. Keep the adjacent `docs` folder in place for this development version.

## Pick a first experiment

| Puzzle | What to change | What to watch |
|---|---|---|
| [Facets](../research/puzzles/twin_family.md) | Change the pad shape and joint width | Four pieces keep the same ideal assembly pattern while the volume changes. Eight printed clusters form four bonded pieces. |
| [Aspect](../research/puzzles/ferry_family.md) | Use layouts 1 → 2 and a 12 mm cell height. Try widths 10, 18 and 26 mm. | A different route minimizes travel at each setting. Use **New design** to choose different layouts. |
| [Tracks](../research/background/slot_construction.md) | Select Research 57 and switch between Discs and Cards | Two physically different constructions share the same solution. The 57 crossings refer to the ordinary escape. [The 135-crossing proof](../research/observation/history_proof.md) uses extra rules. |
| [Ghost](../research/observation/diagnosis.md) | Set extra bends and extra levels to zero | Ordinary escape takes 30 beats. Make both pawns finish without any ghost surviving in 36. |
| [Channel](../research/puzzles/rings.md) | Select One ring, download a kit, then select Two rings and save just the port sheet | Exchange layer 3. Four printed layers can be reused. Covering every row changes from 17 to 18 crossings. Supply a 6 mm ball. |

Use **Save recipe** to keep a design. **Open recipe** regenerates and checks the saved data. Keep your working edition of the kit with your recipes. Camera position and zoom do not affect the files.

## Make a board from your own theory

In Channel, select **Build from a graph**, paste this example and choose **Build graph**.

```json
{
  "vertices": ["A", "B", "C"],
  "start": "A",
  "goal": "C",
  "edges": [
    ["A", "B", "in", "out"],
    ["B", "B"],
    ["A", "B"],
    ["B", "C"]
  ]
}
```

Each row is reversible. The optional third and fourth entries label each direction in the guide. The two A–B rows count separately. The B–B row loops through a second port at B. **Reach** takes two crossings, **Every row** takes five. The kit reconstructs the connectivity from the geometry before solving. It rejects unreachable missions, unidentified stations and layouts that start solved. Graphs can have up to 16 stations and 24 rows. The selected bed must still fit each single part.

A directed rule, hidden controller or force constraint needs its own argument. The compiler does not infer such rules from names. See the [physical realization paper](../research/universal/realization.md).

## Prepare the print

Choose a square bed in millimeters. Use **Print bed** to inspect the packing, then **Download print kit**. Use the numbered 3MF plates or the individual STL files for printing. Both describe the same set of parts. Avoid printing both sets. Import at 100% in millimeters. The kit provides geometry, instructions and a separate solution. Choose the printer, material and slicing settings in your slicer.

These are untested physical prototypes. Check clearances and layer previews, especially small guide slots, pin fits and the Facets bond. Test one critical fit before printing a full set. Some challenges rely on hand guidance or rules that players enforce. Keep small parts and loose balls away from young children.

## Reproduce the kit

Run these from the repository root. The project uses standard Python and Node libraries for this part.

```powershell
node --test --test-concurrency=1 "tests/*.test.js"
python -B maker/package.py --check
```

To refresh the download after an intentional source change, run `python -B maker/package.py`. The packager reads the local scripts and CSS, embeds them in one page and writes a fixed-order ZIP. The check compares its contents with current source without extracting files. Read [the generator interface](CONTRACT.md) before adding another engine.
