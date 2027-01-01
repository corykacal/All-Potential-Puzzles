# ![All Potential Puzzles](art/all-potential-puzzles.png)

[![Open Puzzle Workshop. Generate, preview and print puzzles in your browser.](art/workshop.png)](https://corykacal.github.io/All-Potential-Puzzles/)

**[Launch Puzzle Workshop ↗](https://corykacal.github.io/All-Potential-Puzzles/)** to design, preview and print puzzles in your browser. Free, open source and no installation required.

| [![Crossgrain](docs/comb.png)](https://corykacal.github.io/All-Potential-Puzzles/#comb) | [![Toggles](docs/toggles.png)](https://corykacal.github.io/All-Potential-Puzzles/#toggles) | [![Breakwater](docs/posts.png)](https://corykacal.github.io/All-Potential-Puzzles/#breakwater) | [![Roll](docs/roll.png)](https://corykacal.github.io/All-Potential-Puzzles/#roll) | [![Blackout](docs/blackout.png)](https://corykacal.github.io/All-Potential-Puzzles/#blackout) | [![Tilt](docs/tilt.png)](https://corykacal.github.io/All-Potential-Puzzles/#tilt) | [![Loop](docs/loop.png)](https://corykacal.github.io/All-Potential-Puzzles/#loop) | [![Quilt](docs/quilt.png)](https://corykacal.github.io/All-Potential-Puzzles/#quilt) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **[Crossgrain](https://corykacal.github.io/All-Potential-Puzzles/#comb)**<br>Turn nine tiles over with room for four off the tray. | **[Toggles](https://corykacal.github.io/All-Potential-Puzzles/#toggles)**<br>Transfer six switches under three different rules. | **[Breakwater · Posts](https://corykacal.github.io/All-Potential-Puzzles/#breakwater)**<br>Turn pairs and move the dot to match the target picture. | **[Roll](https://corykacal.github.io/All-Potential-Puzzles/#roll)**<br>Roll across new bridges from 1 up to 6 up. | **[Blackout](https://corykacal.github.io/All-Potential-Puzzles/#blackout)**<br>Turn and flip the plates to block every opening. | **[Tilt](https://corykacal.github.io/All-Potential-Puzzles/#tilt)**<br>Start on circles. Tilt to cover all four flags at once. | **[Loop](https://corykacal.github.io/All-Potential-Puzzles/#loop)**<br>Turn two handles to flags while keeping one loop. | **[Quilt](https://corykacal.github.io/All-Potential-Puzzles/#quilt)**<br>Flip rows and columns to match the notches. |

Free the ring in [Relay](https://corykacal.github.io/All-Potential-Puzzles/#relay), move the gap in [Ferry](https://corykacal.github.io/All-Potential-Puzzles/#corners), clear a lane in [Sliders](https://corykacal.github.io/All-Potential-Puzzles/#sliders), turn [Dials](https://corykacal.github.io/All-Potential-Puzzles/#dials) or build a [ten-piece Interlock](https://corykacal.github.io/All-Potential-Puzzles/#interlocks-10).

**[Print a kit once](KITS.md)** and play new challenges with the **Download challenge PDF** button. Each sheet includes the start, goal and rules. Compare measured difficulty at the same seed, adjust generation with **Expert controls**, or choose size and fit under **3D print settings**. Export **STL** or **3MF** files. [View the MIT-licensed source](docs).

**[Download the offline Research Kit](https://github.com/corykacal/All-Potential-Puzzles/raw/refs/heads/main/downloads/Puzzle-Research-Kit.zip)** for five experiments. Extract the ZIP and open `Puzzle Research Kit.html`. Turn a graph into a two-level ball maze, find a hidden rule, switch the same pin puzzle between discs and cards, change the proportions of a sliding tray or make four faceted pieces. Save a recipe to reproduce the design, or download a kit with separate print plates, parts, instructions and a solution. [See how the engines work](maker/CONTRACT.md).

**[Explore the research](research/README.md)** or [contribute a result](CONTRIBUTING.md). The [family catalog](research/families.csv) connects claims to tests, proofs and open questions. The [comparison tool](research/compare.md) finds the shortest record on which two finite mechanisms disagree.

Compare the **Start state** and **Win state** of each puzzle. Pick **How to solve** to see the solution step by step in 3D. [The workshop guide](WORKSHOP.md) explains the winning conditions, difficulty scores and print options. These are digital prototypes. Check fit and supports in your slicer before printing.

**Can a computer invent a mechanical puzzle, prove how it works, and give you the parts to print?**

We started **All Potential Puzzles** to build a universal model of physical interlocking. A wooden block catches on its neighbor. A pin can move only when three grooves line up. A ring slips through a gap only when you turn it just so. We want one way to describe how pieces block and release each other across all of those puzzles.

The idea is to run puzzle design backwards. Start with a trick you want the player to discover, like *two pieces have to move together*. Let the computer generate shapes that might make it happen. Then figure out why the trick works, prove whether the player really needs it, and turn the design into something you can hold.

Our first working generator designs **split rings and frames**. The code finds solutions and produces printable parts. We’re still developing the general theory and the tools to apply it to other kinds of puzzles.

## Why can’t you just twist the ring off?

The puzzle on the cover is [Relay](Relay). Your job is to free the gold ring from the blue frame. Both have gaps, so it looks like lining up two openings should do it. Try tracing the way out with your finger.

1. **Generate the puzzle.** Our [generator](search.py) tried 792 ways to put five gaps in a two-rail frame. After counting mirror images once, just three layouts made all five gaps necessary. Relay is one of them.
2. **Find the trick.** Think of the spaces between the rails as rooms and the gaps as doors. In Relay there’s only one route from the starting room to the outside. It takes you *inward* first.
3. **Prove it.** The [illustrated solution](Relay/assembly.svg) shows that five crossings are enough. The [geometry proof](research/wire_projection.md) explains why tilting or tumbling the ring in three dimensions can’t skip a door. Together they give an exact minimum of **five crossings**.
4. **Make the parts.** The [CAD builder](build.py) turns the same layout into a [frame](Relay/frame.stl) and [ring](Relay/ring.stl). The final test is to print them and see whether the real gaps let the ring through where they should.

## Four more ways to get stuck

| [![Two pairs of interlocking blocks sliding apart](art/false-twin.png)](research/false_twin.md) | [![A gold key lifted above six sliding pieces in a square tray](art/ferry.png)](research/ferry.md) |
| --- | --- |
| **[False Twin](research/false_twin.md) · Interlocking blocks**<br>Four identical pieces fill the same box two ways. One comes apart in pairs, as shown. In the other, the pieces lock so tightly that even moving all four at once can’t free them in the ideal rigid model. | **[Ferry](research/ferry.md) · Sliding pieces**<br>Lift the gold key out of the top of the tray. Can you slide the other six pieces around to make room for it at the bottom left? Of 66 starting layouts, only one works. It takes at least 16 one-square slides. |
| [![A red puck among twelve posts and a larger yellow puck beside the board](art/breakwater.png)](research/breakwater.md) | [![Three stacked dials with different tracks and a shared red-tipped pin](art/crescent.png)](research/crescent.md) |
| **[Breakwater](research/breakwater.md) · Escape through gaps**<br>Try each puck from the center. The red one can slip out. The yellow one stays trapped even if you remove any one post. Only four of [196 layouts](research/barrier_census.md) pass both tests, all rotations of the one shown. | **[Crescent](research/crescent.md) · Three moving mazes**<br>Turn three discs to guide one pin through all three tracks at once. The shortest escape takes 57 inward or outward steps. Make five little windows light up in a crescent before you leave and the shortest route grows to 91. |

The Blender illustrations show the research designs. The workshop makes playable variants, including a Dials prototype with Crescent’s 57-crossing tracks. It omits the optional light puzzle. The results above assume the exact shapes and rules in the linked notes.

We’re also exploring [knots and tethers](research/tangles.md), [gears and blocked turns](research/rotations.md), and [mechanisms with hidden controls](research/hidden_state.md). Browse the [research index](research/README.md) or read [what the universal model needs to capture](research/model_contract.md).

## Print a split-ring puzzle

| Design | Parts to print | Inspect the assembly | Solution |
| --- | --- | --- | --- |
| [Relay](Relay) | [Frame](Relay/frame.stl) · [Ring](Relay/ring.stl) | [STEP](Relay/assembled.step) | [5 crossings](Relay/assembly.svg) |
| [Switchback](Switchback) | [Frame](Switchback/frame.stl) · [Ring](Switchback/ring.stl) | [STEP](Switchback/assembled.step) | [9 crossings](Switchback/assembly.svg) |

**Both designs passed the digital checks and still need a physical print test.** Start with Relay. The STL files use millimeters. Print the two pieces separately, flat side down at 100% scale. Suggested starting settings are PLA, a 0.4 mm nozzle, 0.16 mm layers and four walls. Check the rounded undersides and the finish inside the gaps. Never force the ring.

<details>
<summary><strong>Generate a design and run the checks</strong></summary>

Run these commands from the repository root. The search and regression tests use only the Python standard library. Choose a fresh output folder. Rank 1 reproduces Relay, and rank 2 gives you a different layout.

```sh
python -B test_model.py
python -B search.py --rails 2 --sectors 4 --rank 2 --out Trial
```

For CAD, the illustrated guide and the optional topology experiments, use Python 3.12 and the packages in [requirements.txt](requirements.txt).

```sh
python -m pip install -r requirements.txt
python -B build.py Trial
python -B guide.py Trial
python -B verify.py Trial
```

The following report commands replace their corresponding JSON files. The final command requires Lean.

```sh
python -B systems.py
python -B exact.py
python -B knots.py
lean Puzzle.lean
```

Lean 4.12 checked the finite certificates in [Puzzle.lean](Puzzle.lean). The [argument connecting continuous motion to gate crossings](research/wire_projection.md) is a separate written proof. Each design folder includes the chosen layout, ranked alternatives and verification results.

</details>

<details>
<summary><strong>How the model works and what we’ve tested</strong></summary>

The [model contract](research/model_contract.md) separates the pieces and their movements, the goal, what the player can observe, the proposed physical build and the evidence behind each claim. The [search notes](research/search_design.md) explain how we look for different behaviors.

A legal sequence proves a solution exists. To prove impossibility, one approach is to list a set of positions that includes the start, contains no goal and has no legal way out. A search that simply runs out of time leaves the question open.

- **Rigid wires.** [search.py](search.py) finds upright routes through a flat frame. [THEORY.md](THEORY.md) explains the original geometry.
- **Knots and links.** [knots.py](knots.py) tests closed knots and looks for evidence that links cannot separate. The Whitehead link has linking number zero and a nonzero Jones evaluation at i. Open wires need a different model.
- **Guided interlocks and locks.** [systems.py](systems.py) models bars that slide one cell at a time and switches that depend on other switches. One four-switch lock needs ten flips.
- **Shared controls.** Synchronizing four- and six-position dials preserves relative parity. In a separate five-gate experiment with two switches, 138,594 of 262,144 variants were unreachable. Of the rest, 43 reached the longest minimum of 13 actions. [experiments.json](experiments.json) records solutions and distance checks. These mechanisms still need hardware designs.
- **Shared tracks.** On [Crescent’s tracks](research/interaction_search.md), clearing a winding record takes 75 steps and visiting the light checkpoint takes 91. Requiring both takes 135, which is 26 more than adding the two extra costs separately would predict.

The counts measure specific moves under stated rules. Human difficulty and historical originality remain open questions.

</details>

[MIT license](LICENSE) · Linked publications belong to their respective authors.
