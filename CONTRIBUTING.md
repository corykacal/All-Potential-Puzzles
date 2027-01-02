# Contributing a puzzle result

The research collection is for finding and testing rules. The offline maker is for people who want to turn a supported rule into parts they can hold. A theorem is welcome even when there is no print design yet.

## Search before you start

This step is required for every contribution. The library holds thousands of pages, and much of what looks new is already proved, published or known to fail. Describe your idea in one sentence:

```sh
python -B lab/find.py --new "two hidden bars are enough for three switches"
```

Read the closest results with `--read <name>` and follow what they rest on with `--links <name>`. Search again in other words if nothing fits. Name the closest earlier result in your note and say what yours adds. Run the same search before you hand off, because the library may have grown. [AGENTS.md](AGENTS.md#keep-the-library-in-order) lists the other commands, and [Search the library](guides/searching.md) shows more ways in. Python is the only requirement.

## Research

1. Read [the topic index](research/README.md) and the last few changes to the papers closest to your question. Search titles and section headings before loading an entire file. Check the [atlas](research/background/atlas.md) for neighboring models that might challenge your assumptions.
2. State a question that could be proved wrong. Define the parts, start, goal, permitted operations, observation channel, reset and cost. State whether pieces can rotate, move together, bend, lift or pass through a boundary. Give a small example.
3. Separate published results, new deductions, finite experiments, conjectures and measurements. Link primary sources next to the claims. Report unresolved prior art. Preserve a minimal counterexample when a claim fails.
4. For an experiment give the input domain, ordering and symmetry rules, sampling or enumeration method, checks, any stop condition and the precise output being counted. Include a small replay test or independent verifier. Keep compact evidence. Avoid committing search trees, caches, captures and intermediate meshes.
5. Ask an independent reviewer to try a different representation or a cheaper escape. Before publishing, check the latest papers again. Add a link where a new argument transfers and name the first assumption that would block the transfer. Update the [research index](research/README.md) with a question a reader can recognize.
6. For Lean include an exact command and toolchain. Check the file from source and identify any physical or mathematical premises outside the formal proof. No silent admissions.

## From a theorem to a print

Start with a small, deterministic constructor for mathematical instances and its checker. Identify a parameter that changes the player's choices. Keep different physical media free to render the same rules. Bind each material assumption to its own construction. Include the release and reset motions, clearances, print orientation, support needs and a failure test.

Follow the [offline interface](maker/CONTRACT.md). A recipe is a small data file. Loading one must never execute code or depend on a service. Keep the expensive exploration in the research tools and include a local way to reproduce the particular puzzle, its parts and a solution.

Before calling a new design ready, distinguish the levels of evidence. A witness proves one route. An optimality certificate rules out cheaper ones under stated assumptions. A validated export checks a file. Slicer tests and hands-on trials answer separate questions. Record failed prints and unintended moves with dimensions and fit, including results that invalidate the theory-to-object mapping.

## Baseline checks

Run from the repository root. The Python baseline uses `python -B test_model.py`. Check the original theorems with `lean Puzzle.lean` and each new self-contained Lean file separately, for example `lean proofs/Lifting.lean`. The initial checks used Lean 4.12.0. Use `git diff --check` and verify links, citations and scope before submitting.
