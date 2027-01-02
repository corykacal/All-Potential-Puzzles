# Punchcard

Three sliders lie in a tray and a bar is trapped across them. Get the bar off. A red card under the bar decides where it can drop, and another card makes another puzzle out of the same parts.

| Start | Solved |
| --- | --- |
| The bar is stuck on the tray, all sliders are near | The bar is off, all sliders are away |

![Card 1, start and solved](card1.png)
![Card 2, start and solved](card2.png)
![Card 3, start and solved](card3.png)

The fewest pushes are 3, 5 and 7 for these cards.

## How to play

1. Lift the bar a little and slide it along the tray.
2. Over a hole it drops, if all three sliders let it in.
3. Dropped, it frees one slider. Push that slider.
4. Get all three sliders to the far side. Then lift the bar and slide it off at the right.

To reset, turn the tray over and push the card out. Pull the sliders near, slide the bar on from the left and push the card back in from below.

## Use it for your own rules

`Punchcard` in [punchcard.js](punchcard.js) takes a list of rules:

```js
{places:[2,2,3],                                  // places of each slider
 docks:[{free:2,from:0,to:1,need:[[1],[0,1],null]}]} // slider 2 moves between 0 and 1 while slider 0 is at 1
```

`PunchcardMesh.parts(plan(spec),open)` in [punchcard-mesh.js](punchcard-mesh.js) returns the printable parts. `open` has a 1 for every rule that gets a hole. `Punchcard.chain(n)` is the list for the Chinese rings. Why the parts play exactly the list is written in [One bar and a punched card](../../../research/universal/punched_card.md).

## Checks

| Command | What it does |
| --- | --- |
| `node lab/manifest/punchcard/test.js` | Compares the free space of the parts with the rules, for all 4,096 cards and for other lists. Includes failing cases. About 3 s |
| `node lab/manifest/punchcard/test.js meshes \| py -3 -B lab/manifest/punchcard/meshes.py` | The same for three sliders, read from the finished meshes. About 15 s |
| `node lab/engine/check.js lab/manifest/punchcard 42 --level 2` | Printing, assembly, every legal and blocked move, and both again with fatter and thinner parts |
| `node lab/engine/look.js lab/manifest/punchcard 42 --level 2 --poses start,win` | Draws the pictures |

All pass for levels 0 to 2 with seed 42. That includes the run with fatter and thinner parts.

## Limits

- Nothing has been printed. The checks keep the bar level, so they say nothing about tilting or about how the drop feels.
- With three sliders that have two places each, no solution needs more than 7 pushes, and only six cards without loops need 7. The top level always picks the same card. Longer puzzles need a fourth slider or a third place.
- The tray holds the floor with pegs. The card is held by its fit.
