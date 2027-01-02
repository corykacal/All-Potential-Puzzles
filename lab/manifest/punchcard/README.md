# Punchcard

Three sliders lie in a tray and a bar is trapped across them. Get the bar off. A red card under the bar decides where it can drop, and another card makes another puzzle out of the same parts.

**Do not print this version.** The bar can lean. Once the parts are about 0.4 mm lower than drawn, one end slips past a slider that should stop it. See [Limits](#limits).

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

The quickest way is a text file of rules, see [the tools](../README.md). In code, `Punchcard` in [punchcard.js](punchcard.js) takes a list of rules:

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
| `node lab/manifest/punchcard/test.js meshes \| py -3 -B lab/manifest/punchcard/tip.py` | Leans the bar and looks for a pose in which one end slips past a stop. About 25 s |
| `node lab/engine/check.js lab/manifest/punchcard 42 --level 2` | Printing, assembly, every legal and blocked move, and both again with fatter and thinner parts |
| `node lab/engine/look.js lab/manifest/punchcard 42 --level 2 --poses start,win` | Draws the pictures |

All pass for levels 0 to 2 with seed 42. That includes the run with fatter and thinner parts.

## Limits

- **The rules hold for a level bar.** At one stop `tip.py` searched for a leaning bar that gets past it. With the parts as drawn the best pose still has 2.5 mm³ of plastic in the way. With the far slider and the card 0.3 mm lower that shrinks to 0.2 mm³, and at 0.4 mm the end goes through. A print can easily be that far off. Wider side gaps hardly change it. The other stops were not searched.
- [tilt.js](tilt.js) looks at all stops at once but allows more motions than the plastic does. It agrees with the rules for a level bar and cannot rule out a leaning one.
- **Suggested fix, not checked:** replace the bar that drops by a key that lies across the sliders and turns a quarter at a dock. All its teeth turn together, so no end can go in alone. Each slider needs a wide tooth that holds it and a second tooth that swings into a deep pocket when the slider may move. The list of moves stays the same.
- Nothing has been printed.
- With three sliders that have two places each, no solution needs more than 7 pushes, and only six cards without loops need 7. The top level always picks the same card. Longer puzzles need a fourth slider or a third place.
- The tray holds the floor with pegs. The card is held by its fit.
