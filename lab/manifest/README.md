# From rules to parts

Small tools for the step after the idea. You have an object people want to open, free or finish, and you need a mechanism that follows your rules. They do not find the idea. Read [Find a puzzle worth building](../../guides/finding_good_puzzles.md) first.

| You have | Use | You get |
| --- | --- | --- |
| A list of rules such as "A moves while B is far" | `rules.js` | fewest pushes, a picture, a tray with one bar and a card |
| A list of which dials must touch | `dials.js` | centre and radius of every dial, flat or on a ball |
| A web of dials and no rules yet | `search.js` | teeth that make a deep puzzle |
| Caps on a ball and a solid to spread over them | `picture.js`, `mold.js` | caps that show the solid at one setting only |

## Rules in, bar and card out

```
node lab/manifest/rules.js lab/manifest/example.rules --picture look.png
```

The [example](example.rules) has three sliders and five rules, one of them switched off. It needs 4 pushes and reaches 9 of 12 positions. The tool also compares the free space of the parts with the rules.

Use it to try out rules and see how deep they are. Every move can be undone, one slider moves at a time, and there are no dead ends. It refuses one-way rules. **Do not print the parts yet.** The comparison keeps the bar level, and a real bar can lean past a stop. [Punchcard](punchcard/README.md#limits) has the numbers and a suggested fix. Why the rules hold for a level bar is in [One bar and a punched card](../../research/universal/punched_card.md).

## Touching dials

```
node lab/manifest/dials.js A-B A-C A-D B-C C-D D-B D-E C-E
node lab/manifest/dials.js A-B B-C C-D D-A A-C B-D --ball
```

Each pair touches and all other pairs stay apart. Use it when neighbours have to block or drive each other and you want to choose who the neighbours are. Every web that can be drawn without crossings works, by the [circle packing theorem](https://en.wikipedia.org/wiki/Circle_packing_theorem). `web.js` computes the radii step by step as in Collins and Stephenson, *A circle packing algorithm*. The dials can differ a lot in size. In the first example the smallest radius is a sixth of the others, which may be too small to print.

## What the search found

In `lean.js` a dial turns only while no neighbour leans a tooth into it. `search.js` tries random teeth and keeps the deepest puzzles. On twelve dials placed like the faces of a dodecahedron the three best need 75, 105 and 117 turns, among 39,768, 29,427 and 21,020 positions. They are in [capcube.json](capcube.json), and `test.js` solves them again. So simple teeth on a regular web are deep enough, and the hard part is the goal. These are the best of a random search and not a limit.

![Twelve caps at a start and as a cube](capcube.png)

`node lab/manifest/capcube.js OUT.png` draws the first of them with a cube spread over the caps. It is a picture of generated parts. Nobody has checked that it can be put together, and it has not been printed.

## What prints well

These come from drawing and checking parts on screen, not from prints.

- **Works:** blind grooves in one plate, prongs with a toe that hooks under a ledge, and caps that stay inside their own cone from the middle of a ball.
- **Straight prongs from above** cannot hold a slider. They need the toe.
- **Lanes cut right through a plate** leave loose islands when they join at several places. Use blind grooves.
- **A bar that drops** comes down at one end first. Guide it over about 30 mm or turn a key instead.
- **A card pushed in from the side** can be shifted by one hole and then opens the wrong docks. Put it in from below.

## Checks

`node lab/manifest/test.js` takes about a second. `node lab/manifest/punchcard/test.js` checks the tray.
