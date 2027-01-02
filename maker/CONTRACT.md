# Adding a research puzzle

The Research Kit shares its browser engines with the [Workshop](../docs). It runs locally from unpacked files. An offline generator must be deterministic for a fixed version, recipe and runtime. Do all expensive discovery outside the browser. Use classic scripts with no runtime dependency downloads, user code, storage or analytics.

The initial [design study](../research/background/offline_draft.md) considered a separate mesh API. The working interface below lets us share the renderer, shapes and export checks.

## Engine boundary

Read [core.js](../docs/core.js) and [Ferry](../docs/ferry.js) for a small complete example. Register a new entry in `PuzzleLab.engines` from a classic script. Give it a lowercase family ID, title and subtitle. Each field is either `[key, label, minimum, maximum, step]` or `[key, label, choices]`. Use meaningful units in labels. Implement `defaults(level, size)` and `build(params, level, seed)`. Level and size are integers in 0…2. Seed is in 0…999999. Use `PuzzleLab.random(seed)` for deterministic sampling.

Keep the mathematical construction and solver pure. They should be usable without drawing or fabricating the design. Document the exact solution cost, any finite search limit, the starting layout, a winning route and the distinction between physical and model assumptions. Vary geometry independently of rules whenever possible.

Return the following properties from build.

| Key | Value |
|---|---|
| parts | One assembled part descriptor for every physical copy |
| layout | Compact, stable data defining the exact mathematical instance |
| metric, secondary | Two pairs of the form [value, label] |
| rules, print, solution | Plain text with legal moves, assembly, tolerances and an actionable solution |
| diagrams | Optional array of text grids |
| path | Optional engine-specific replay evidence |

## Geometry, release and tests

Use [PuzzleGeometry](../docs/geometry.js). A mesh has `v` as XYZ millimeter positions and `f` as oriented triples of indices. Build in print orientation. `part(name, mesh, color, center, rotate, invert)` uses unique names, hex colors, assembled bounding-box center, a Z rotation in radians and an optional 180° flip about X before the rotation. Print translation is independent of the preview.

Call `KitSession.generate(family,level,size,seed,params)` to validate parameters and generate the instance. This calls the shared engine without the Workshop's separate finishing options. Register the family in the allowlist in [session.js](session.js). Record the generated recipe, including the layout. Regenerate before exporting. Never execute or trust mesh data supplied by a recipe.

Test default and edge cases under Node using the same scripts and in the local browser. Check topology after translation, horizontal bed limits, plate spacing, solution replay and repeat generation. Check that medium changes preserve the exact rule instance where promised. A mesh validator cannot prove clearance or certify a printer. Record hands-on evidence separately.

See the [contribution guide](../CONTRIBUTING.md) and [export profile](../research/background/export_contract.md).
