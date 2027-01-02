# [![All Potential Puzzles](art/all-potential-puzzles.png)](https://corykacal.github.io/All-Potential-Puzzles/)

**Can a computer invent a mechanical puzzle, prove how it works and give you the parts to print?**

We design puzzles backwards. Start with a trick the player should have to discover, like a ring that must move *inward* before it can come off. Find rules that force the trick and prove that they do. Then let the computer generate the puzzle, its solution and its parts.

[![Open Puzzle Workshop. Generate, preview and print puzzles in your browser.](art/workshop.png)](https://corykacal.github.io/All-Potential-Puzzles/)

**[Open Puzzle Workshop ↗](https://corykacal.github.io/All-Potential-Puzzles/)** It's free and there's nothing to install. Choose a puzzle and a difficulty, play it or watch the solution in 3D, then print a challenge sheet or save the parts as STL or 3MF.

[How one works](#why-cant-you-just-twist-the-ring-off) · [Pick a puzzle](#pick-a-puzzle) · [Print one](#print-one) · [What's proven](#whats-proven-and-what-isnt) · [Contribute](#contribute) · [For AI agents](#for-ai-agents)

## Why can't you just twist the ring off?

<a href="https://corykacal.github.io/All-Potential-Puzzles/#relay"><img align="right" width="360" src="art/relay.gif" alt="Animation of Relay. The yellow ring moves inward through a gap in the blue frame, swings around and slides out until it comes free."></a>

The puzzle on the cover is [Relay](https://corykacal.github.io/All-Potential-Puzzles/#relay). Free the ring from the blue frame. Both have gaps, so it looks like lining up two openings should do it. The animation solves an easier layout with three crossings.

1. **Generate it.** Our [search](search.py) tried 792 ways to put five gaps in a two-rail frame. Counting mirror images once, just three layouts make all five gaps necessary. Relay is one of them.
2. **Find the trick.** Think of the spaces between the rails as rooms and the gaps as doors. There's only one route from the starting room to the outside, and it takes you *inward* first.
3. **Prove it.** The [illustrated solution](Relay/assembly.svg) shows that five crossings are enough. The [written proof](research/puzzles/wire_projection.md) explains why tilting or tumbling the ring can't skip a door. Together they give an exact minimum of **five**.
4. **Make it.** The [CAD builder](build.py) turns the same layout into a [frame](Relay/frame.stl) and a [ring](Relay/ring.stl) you can print.

<br clear="both">

## Pick a puzzle

Each picture is rendered from the puzzle's own 3D parts. Click one to open it.

<p align="center">
<a href="https://corykacal.github.io/All-Potential-Puzzles/#corners"><img width="256" src="art/puzzles/corners.png" alt="Ferry. Move the gap."></a>
<a href="https://corykacal.github.io/All-Potential-Puzzles/#sliders"><img width="256" src="art/puzzles/sliders.png" alt="Sliders. Clear a lane."></a>
<a href="https://corykacal.github.io/All-Potential-Puzzles/#dials"><img width="256" src="art/puzzles/dials.png" alt="Dials. Synchronized tracks."></a>
<a href="https://corykacal.github.io/All-Potential-Puzzles/#breakwater"><img width="256" src="art/puzzles/posts.png" alt="Breakwater. Match the pattern."></a>
<a href="https://corykacal.github.io/All-Potential-Puzzles/#interlocks-10"><img width="256" src="art/puzzles/blocks.png" alt="Interlocks. Pack solid blocks."></a>
<a href="https://corykacal.github.io/All-Potential-Puzzles/#comb"><img width="256" src="art/puzzles/comb.png" alt="Crossgrain. Turn all nine tiles."></a>
<a href="https://corykacal.github.io/All-Potential-Puzzles/#toggles"><img width="256" src="art/puzzles/toggles.png" alt="Toggles. Turn all six pegs away."></a>
<a href="https://corykacal.github.io/All-Potential-Puzzles/#roll"><img width="256" src="art/puzzles/roll.png" alt="Roll. One up to six up."></a>
<a href="https://corykacal.github.io/All-Potential-Puzzles/#tilt"><img width="256" src="art/puzzles/tilt.png" alt="Tilt. Cover four flags."></a>
<a href="https://corykacal.github.io/All-Potential-Puzzles/#blackout"><img width="256" src="art/puzzles/blackout.png" alt="Blackout. Block the light."></a>
<a href="https://corykacal.github.io/All-Potential-Puzzles/#loop"><img width="256" src="art/puzzles/loop.png" alt="Loop. Keep one loop."></a>
<a href="https://corykacal.github.io/All-Potential-Puzzles/#quilt"><img width="256" src="art/puzzles/quilt.png" alt="Quilt. Match the notches."></a>
</p>

Every puzzle has a question behind it. Follow the link to see what we found.

| Puzzle | Your goal | The question behind it | Engine |
| --- | --- | --- | --- |
| **Relay** | Free the ring from the frame. | [Which gaps can't the ring avoid?](research/puzzles/wire_projection.md) | [relay.js](docs/relay.js) |
| **Ferry** | Slide the tiles until the gap reaches the opposite corner. | [Which packings leave room to move?](research/puzzles/ferry.md) | [corners.js](docs/corners.js) |
| **Sliders** | Slide the bars to bring the grip across the tray. | [What's the fewest slides that can free a bar?](systems.py) | [sliders.js](docs/sliders.js) |
| **Dials** | Turn the discs and guide one pin out through all of them. | [Can turning discs follow the same rules as a straight track?](research/tracks/dial_transfer.md) | [dials.js](docs/dials.js) |
| **Breakwater** | Turn pairs of dominoes to match the picture. | [Which posts still hold a puck after one breaks?](research/puzzles/breakwater.md) | [breakwater.js](docs/breakwater.js) |
| **Interlocks** | Slide pieces together into a solid block. | [Can the pieces fit, yet never come apart?](research/puzzles/false_twin.md) | [blocks.js](docs/blocks.js) |
| **Crossgrain** | Turn over all nine tiles with at most four off the tray. | [Why are three not enough?](research/puzzles/comb_puzzle.md) | [comb.js](docs/comb.js) |
| **Toggles** | Turn six pegs away from you in six turns. | [What happens when only the rule changes?](guides/workshop_concepts.md) | [toggles.js](docs/toggles.js) |
| **Roll** | Roll a die from 1 up to 6 up. | [How does each roll limit the next?](research/puzzles/rolling_mission.md) | [roll.js](docs/roll.js) |
| **Tilt** | Tilt the tray until four pucks cover four flags at once. | [What does it cost to land every piece together?](research/travel/three_clocks.md) | [tilt.js](docs/tilt.js) |
| **Blackout** | Stack the plates so no light gets through. | [When do holes line up?](research/observation/mirror_budget.md) | [blackout.js](docs/blackout.js) |
| **Loop** | Turn two handles to the flags and keep the track in one loop. | [Which extra turns must you borrow?](research/puzzles/weave_puzzle.md) | [loop.js](docs/loop.js) |
| **Quilt** | Flip whole rows and columns to match the notches. | [Can you turn one tile without touching it alone?](research/puzzles/hand_probe.md) | [quilt.js](docs/quilt.js) |

## Print one

Print a kit once, then reset it with a new challenge sheet whenever you like. [See which kits can be reused](guides/kits.md).

- **In your browser.** Open the [Workshop](https://corykacal.github.io/All-Potential-Puzzles/), choose size and fit under **3D print settings** and save the parts. The [Workshop guide](guides/workshop.md) explains every option.
- **Without internet.** Download the [Puzzle Research Kit](https://github.com/corykacal/All-Potential-Puzzles/raw/refs/heads/main/downloads/Puzzle-Research-Kit.zip), extract it and open `Puzzle Research Kit.html` for [five experiments](maker/README.md). The Workshop also runs offline from [`docs/index.html`](docs/index.html).
- **The cover puzzle.** [Print Relay or Switchback](THEORY.md#print-a-split-ring-puzzle), which needs nine crossings where Relay needs five.

These are digital prototypes. The computer has checked the shapes, but nobody has recorded a test print yet. Check fit and supports in your slicer, and never force a part.

## What's proven, and what isn't

We want one model that describes how pieces block and release each other in every kind of puzzle. We're still building it. The [research index](research/README.md) shows how far it reaches and where it stops. Along the way we've found some surprising ways to get stuck.

| <a href="research/puzzles/false_twin.md"><img width="366" src="art/false-twin.png" alt="Two pairs of interlocking blocks sliding apart"></a> | <a href="research/puzzles/ferry.md"><img width="366" src="art/ferry.png" alt="A yellow key lifted above six sliding pieces in a square tray"></a> |
| --- | --- |
| **[False Twin](research/puzzles/false_twin.md)**<br>Four identical pieces fill the same box two ways. One comes apart in pairs, as shown. In the other, even moving all four at once can't free them in the ideal rigid model. | **[Ferry](research/puzzles/ferry.md)**<br>Lift out the yellow key. Can you slide the other six pieces to make room for it at the bottom left? Of 66 starting layouts only one works, and it takes at least 16 slides. |
| <a href="research/puzzles/breakwater.md"><img width="366" src="art/breakwater.png" alt="A small yellow puck among twelve posts and a larger red puck beside the board"></a> | <a href="research/tracks/crescent.md"><img width="366" src="art/crescent.png" alt="Three stacked dials with different tracks sharing one yellow-tipped pin"></a> |
| **[Breakwater](research/puzzles/breakwater.md)**<br>From the center, the small yellow puck can slip out. The larger red one stays trapped even if you remove any one post. Only four of [196 layouts](research/puzzles/barrier_census.md) do both, all rotations of this one. | **[Crescent](research/tracks/crescent.md)**<br>Turn three discs to guide one pin through three tracks at once. Escape takes 57 steps. Light five little windows in a crescent on the way and it takes 91. |

Every claim in the [catalog](research/families.csv) carries its limits and one of these labels.

| Label | What stands behind it |
| --- | --- |
| `proof` | A written argument. Independent review is still needed. |
| `lean` | A proof checked by the [Lean](https://lean-lang.org/) theorem prover. The link to real motion can be a separate argument. |
| `census` | A computer checked every case in a stated range. |
| `review` | A comparison with published work. |
| `proposal` | A design or rule we haven't proven. |
| `open` | A question without an answer yet. |

All of this describes ideal shapes moving under exact rules. How hard a puzzle feels, how well it prints and whether someone thought of it first are separate questions.

## Contribute

| Path | Start here |
| --- | --- |
| **[THEORY](CONTRIBUTING.md#theory)** | Pick an [open question](research/open_questions.md). Show what a player must do, or find a move that disproves a claim. |
| **[PROCEDURAL](CONTRIBUTING.md#procedural)** | Pick a [mechanism](research/background/manifestations.md). Build a generator, a solver or an independent test that reproduces the predicted behavior. |

New here? [Follow Crossgrain from proof to parts](CONTRIBUTING.md#follow-one-example). If you print something, tell us what fit and what didn't.

### Find your way around

| Where | What's inside |
| --- | --- |
| [`docs/`](docs) | The Workshop website. Plain JavaScript, no build step. |
| [`research/`](research/README.md) | One note per question, plus the [claim catalog](research/families.csv). |
| [`lab/`](lab) | Python searches and checkers for those notes. |
| [`proofs/`](proofs) | Lean proofs. |
| [`maker/`](maker/README.md) | The offline Research Kit. |
| [`Relay/`](Relay) · [`Switchback/`](Switchback) | Print files, CAD and illustrated solutions. |
| [`art/`](art) | The pictures on this page and the [scripts that render them](guides/workshop_style.md#render-pictures-from-the-parts). |

## For AI agents

Read [AGENTS.md](AGENTS.md) before you change anything. Run commands from the repository root. You need Python 3 and Node 22.2 or newer, with no packages to install for the checks below.

| Task | Read first | Check with | Expect |
| --- | --- | --- | --- |
| Look up a result | [families.csv](research/families.csv) | `python -B lab/catalog.py crossgrain_moves --related` | Claim, label, limits and the exact line |
| Add or change a claim | [Model contract](research/background/model_contract.md) | `python -B lab/catalog.py --check` | `Local references, IDs and search phrases passed.` |
| Find an open question | [Open questions](research/open_questions.md) | `python -B lab/open_questions.py --detail cone` | Matching questions and next tests |
| Change a Workshop puzzle | [Engine guide](docs/AGENTS.md) | `node --test --test-concurrency=1 "test_*.js"` | `# fail 0` |
| Change the offline kit | [Kit contract](maker/CONTRACT.md) | `node --test --test-concurrency=1 "tests/*.test.js"` | `# fail 0` |
| Change a picture or page | [Style guide](guides/workshop_style.md) | Look at it at desktop and phone widths | Nothing cut off or overlapping |

Generate a puzzle without a browser. The same version, settings and seed always give the same puzzle.

```sh
node -e 'for (const f of ["geometry","core","lettering","engrave","labels","comb"]) require("./docs/"+f+".js"); const p=PuzzleLab.generate("comb",1,1,42); console.log(p.parts.length,"parts"); console.log(p.solution)'
```

Expect ten parts and an 18-action solution. The arguments are family, level, size and seed.

When you report a result, give its label and its limits. A search that runs out of time proves nothing, a working solution doesn't prove a minimum, and a clean 3D model isn't a test print.

## License

[MIT](LICENSE). Linked publications belong to their authors.
