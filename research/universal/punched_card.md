# One bar and a punched card

A list of rules becomes an open tray with sliders, one loose bar and one fixed card. The sliders and the bar stay the same when the card changes. Each hole in the card switches on one rule, and the parts play exactly the rules that have a hole. The program that builds the parts is [Punchcard](../../lab/manifest/punchcard/README.md).

## The rules it takes

There are n sliders. Slider i has places 0 to mᵢ - 1. A rule names one slider i, two neighboring places k and k + 1, and for every other slider j a set Sⱼ of places. It lets slider i move between k and k + 1, in both directions, while every other slider j stands in Sⱼ.

Every puzzle in which one piece at a time moves one step, and every move can be undone, is a list of such rules. In the worst case each single move gets a rule of its own.

## The parts

The bar lies across all sliders. It travels along x, and can sink by one fixed depth. It carries one prong for each slider and one foot. Rule e has a dock at the bar position xₑ.

- **Prong.** A narrow neck with a longer toe at the bottom. From above it has the shape of an L.
- **Slider, upper layer.** One lane along x for every place. At each dock that moves this slider, a crossing joins two neighboring lanes. The neck fits through the crossing and the toe does not, because a ledge hangs over the rest of the crossing.
- **Slider, lower layer.** Pockets under the lanes. At dock e, slider j has a pocket under each place in Sⱼ. The slider that rule e moves has one long pocket from place k to place k + 1, and it runs under the ledge.
- **Card.** Lies in the tray, below the foot. It has a hole at xₑ when rule e is switched on.

## The theorem

Assume that the bar slides along x and z without turning and that each slider slides along y. Take any list of rules and any card. Group the arrangements with the bar raised by what can be reached without sinking the bar.

1. There is one group for each position of the sliders, and in it the bar can travel along the whole tray.
2. Two groups are joined by sinking the bar once exactly when a rule with a hole joins their positions.

So a play with k pushes joins two positions exactly when the rules of the card have a solution with k moves. Travel of the bar is not counted.

**Proof.** Let the bar be raised. Every toe is then in an upper layer. Inside a lane the slider has only its small play. To change lanes, the neck and the toe would both have to pass a crossing. The toe together with the neck is longer than the crossing is wide, so the ledge or a lane wall stops it. So each slider stays at its place. The lanes run along the whole tray, so the bar can travel freely. This gives the first claim.

Let the bar sink. The foot needs a hole, so the bar is at some xₑ with a hole. Every prong needs a pocket, so each slider j other than i stands in Sⱼ, and slider i stands at k or k + 1. While the bar is down, the walls between the holes of the card stop it along x. Pockets that belong to one dock and to different places are separate, so each slider j keeps its place. The pockets of the next dock begin under the last 0.3 mm of the toe. The neck and the rest of the toe still need the pocket of their own dock. Slider i can run along its long pocket, because the toe is now below the ledge. The bar can only rise when every toe is under a lane, so slider i is at k or at k + 1. The bar therefore joins exactly the two positions of the rule. ∎

## Size

The tray grows by one dock for every rule and by one strip for every slider. With the sizes that the program prints, a dock is 5.4 mm, or 10.8 mm when the rule before it moves the same slider.

| Rules | Docks | Tray in mm |
| --- | ---: | --- |
| 3 sliders, each single move of the cube | 12 | 85 × 95 × 18 |
| 4 sliders, each single move | 32 | 193 × 121 × 18 |
| Chinese rings with 3, 4 and 5 rings | 3, 4, 5 | 37 × 95, 42 × 121, 47 × 146 |

The bar adds 6 mm to the width and 9 mm to the height.

A tray that can take every card has n 2ⁿ⁻¹ docks for n sliders with two places. That is exponential, as it has to be for a kit whose cards make every choice of moves. A tray for one puzzle only needs the docks of its rules.

## Next to the two other boxes

| | [Comb and key](two_keys.md) | [Plates on rods](two_keys.md#size) | Bar and card |
| --- | --- | --- | --- |
| Switches | whole positions | whole positions | single moves |
| Loose parts besides the sliders | 2 | 1 for each rule | 1 |
| Exchanged for a new puzzle | a loose key | all rods | a fixed card |
| Three sliders, every puzzle | about 40 × 22 × 46 cells | no fixed set of rods | 85 × 95 × 18 mm |
| Player sees the rule | no | no | yes |
| Checked in Lean | yes | yes | no |

At 3 mm for a cell the comb and key box measures about 120 × 66 × 138 mm. The comb and the key also have to be moved by hand before every push. With plates on rods, 3 plates and 3 rules fill 30 × 18 × 10 cells, and 5 plates with 12 rules fill 104 × 42 × 12 cells. There the player has to move hidden rods.

`one_key` says that one loose part is not enough when every slider moves by one cell. It does not apply here. A push is 7 mm, and the lane, the wall between two lanes and the neck are all narrower. During a push the slider passes places where it is neither near nor far, and in those places the raised bar is stopped. [Two loose parts](two_keys.md#how-many-loose-parts-are-needed) names a key for longer pushes too, which changes with the puzzle. Here the loose bar is the same for every puzzle and only a fixed part changes.

## What a program checked

- [exact.js](../../lab/manifest/punchcard/exact.js) cuts the free space of the bar and the sliders into cells and lists what each dock joins. The result is the list of rules for three sliders with all 12 docks, which covers all 4,096 cards, for four sliders with all 32 docks, for Chinese rings with 4 to 6 rings, and for 25 random lists with 2 to 4 sliders and 2 or 3 places.
- It still holds when the bar is 0.7 mm thinner on each side than planned. At 0.8 mm the sliders come loose. Without the ledges they come loose at once.
- [meshes.py](../../lab/manifest/punchcard/meshes.py) repeats the check for three sliders on the finished meshes, with cubes of 0.25 mm and one layer of cubes taken off the bar.

## Not covered

The proof and the programs above keep the bar level. A real bar can lean. [tip.py](../../lab/manifest/punchcard/tip.py) searches the finished meshes at one stop for a leaning bar that slips past it. With the parts as drawn it found none, and the best pose has 2.5 mm³ of plastic in the way. With the far slider and the card 0.4 mm lower the end goes through. So the margin is about 0.3 mm of height, which is too little for a print, and the other stops were not searched. A key that turns a quarter at a dock, instead of a bar that drops, would bring all teeth in together. That is a suggestion and has not been checked. Nothing has been printed yet. One-way rules and pushes that move two sliders at once are outside the method.

## Earlier work

- Keister's [locking disc puzzle](https://patents.google.com/patent/US3637215) and [SpinOut](https://jaapsch.net/puzzles/spinout.htm) build the Chinese rings as one slider with turning discs. [Cull, Merrill and Van](https://www.jstage.jst.go.jp/article/ipsjjip/21/3/21_378/_article/-char/en) study the family of Gray code puzzles behind them.
- Railway [interlocking frames](https://mysite.du.edu/~etuttle/rail/lock.htm) use bars with notches so that a lever moves only when the other levers allow it.
- Punched cards open mechanical locks in [US4838058](https://image-ppubs.uspto.gov/dirsearch-public/print/downloadPdf/4838058) and [US5884511](https://image-ppubs.uspto.gov/dirsearch-public/print/downloadPdf/5884511).

A web search found no tray in which an exchanged card makes every puzzle of a given size, and no theorem of this kind. Only summaries of these sources were read.
