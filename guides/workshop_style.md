# Puzzle Workshop style guide

Start with the [player guide](workshop.md), [kit compatibility](kits.md) and [implementation guide](workshop_kits.md). Open [the app](../docs/index.html) from the repository root. A visitor should be able to name the puzzle, set it up, see what counts as a win and decide what to print.

## Let the mechanism explain the puzzle

**Pick up and play comes first.** Hand someone [Relay](https://corykacal.github.io/All-Potential-Puzzles/#relay). The ring is caught. They try to slide it free. Once it comes off, they know they won. That is the benchmark for a new design.

Before drawing controls or writing rules, imagine the object on a table in one color. Can someone unfamiliar with it point to what moves, try a legal action, recognize the goal and tell when they have succeeded? Make the challenge figuring out the sequence. If the goal needs a paragraph, try a different physical form for the same mathematics.

For example, a puck already able to escape suggests the puzzle is solved. Breakwater instead gives the player a dotted square and a target picture. They can compare the board to the picture directly. Toggles needs a rule choice, and Crossgrain needs a limit on loose tiles. Treat these extra explanations as design costs. Keep useful exceptions short, try simpler alternatives first and record which cues still need a real first-time player test.

- Keep named families visible. Offer physical versions within a family when the same idea has different hardware. Name the feature a player handles, such as **Grips** or **Posts**. Skip decorative themes, mascots and invented stories.
- Write **Start state** and **Win state** from the player's viewpoint. Give an orientation cue, the moving part and a visible endpoint. For Sliders, face the three notches right. Move the gripped bar to those notches and leave it in the tray.
- Keep **Basic** short. Separate the **Expert** difficulty preset from **Expert controls**. Show the measured quantity with its unit, such as “Shortest solution · 13 slides.” Offer a rule selector when the choice changes the rules. Keep scale, clearance and engraving under **3D print settings**.
- Print only what play requires. If a player can check a pattern by eye against the **Win** diagram in the PDF, skip the extra lid, template or overlay. In Breakwater, players compare every domino and the raised dot with a top-down diagram. Reuse the same parts across challenges.
- Test the kit in one color. Use distinctive shapes, holes, grips or rim notches for orientation. Keep instructions and solution arrows off the play surface. Put identification underneath and variable setups for shared kits on the replaceable sheet.

## Make the reset as clear as the win

Scatter the pieces and put the screen away. On a board with its own route, a player should be able to find both ends from the print. Use the fewest permanent marks that explain the action. Keep the cue identical across seeds and vary the path in between.

| Design | What to do first | What a win looks like |
| --- | --- | --- |
| Roll | Put the die on the one-pip square with one up. Any side can face you. | Reach the six-pip square with six up. The side faces do not matter. |
| Tilt | Put one puck on each circle. | All four flags are covered at once. |

Make a mark look different from a moving part. Check that a loose piece can sit on it, slide or roll across it and reveal it again. Show the bare marks in the guide when pieces hide them in the preview. If a player has to memorize arbitrary numbers or copy four coordinates for a board with permanent endpoints, revisit the design.

## Match the house style

![The All Potential Puzzles masthead. A late-90s window with gold lettering, a chrome-blue Relay and a copper ring over a tiled floor](../art/all-potential-puzzles.png)

This [masthead](../art/all-potential-puzzles.png) sets the frame for the readme and its pictures: a silver window, a navy title bar, dithered pixels and gold serif lettering. Keep its shine and its deep sky for titles and banners.

The website takes after an educational CD-ROM from the 90s. Prerendered toys stand on a checkered floor under a cloudy sky, beside gold lettering that reads All Potential Puzzles over Puzzle Workshop. A little Windows 2000 and XP shows in the blue title bars. The controls are modern and easy on the eyes.

- **Parts are matte toys in primary colors.** They look like molded plastic bricks, with soft light, rounded edges and no reflections. Yellow is what moves first. Blue, red, teal, green and purple tell the other parts apart, and trays are dark slate blue.
- **Keep the set quiet.** Puzzles sit on a pale, plain stage. Soft pale clouds fill the page behind the windows.
- **Keep the dither believable.** On the website it is a fine grain, one screen pixel wide between close shades, like a picture saved for an old display. If the dots are the first thing you notice, bring the shades closer together. The readme pictures keep their larger dots.
- **Show dithered art at its own size.** Readme pictures are drawn at half size, dithered to the palette in [style.py](../art/style.py), then doubled. The website's pictures get their fine grain from `stipple` and stay smooth when the browser scales them. Button symbols have no dither. Never stretch a readme picture to a size between whole steps.
- **Keep the charm in the pictures and the controls calm.** Reuse the cream windows with blue title bars and the softly rounded buttons in [workshop.css](../docs/workshop.css). Blue marks title bars and selections. Gold marks the one main action in a window. Skip hard black bevels, pure white pages and busy patterns behind text.
- **Rendered lettering is for the website title and the masthead.** Set everything else in plain, high-contrast type at 13 px or more.
- **Engines keep their own part colors.** [viewer.js](../docs/viewer.js) shows them as toy colors through its `paints` table. The pictures read the same table, and [diagram-style.js](../docs/diagram-style.js) paints the flat diagrams and the PDF to match. Add a new part color to that table. Exported files keep the original colors.

Use native buttons, labels, selects and ranges. Give icon-only tools an accessible name. Keep keyboard focus visible and selected states apparent through text or shape as well as color. Check Tab order, Enter or Space activation and arrow keys on the timeline. Aim for 40–44 px touch targets where space permits. Keep adjacent tools distinct, allow long captions to wrap and preserve room to scroll beside the canvas.

## Render pictures from the parts

[icon_models.js](../art/icon_models.js) passes assembled workshop meshes to [Blender](../art/render_workshop_icons.py) in memory, so an icon always shows the real parts. A new family needs no setup. It gets the default pose and its own part colors. Choose another pose in `ANGLES` or `poses` if the default hides the defining feature, and check that it reads at 56 px, the size the website shows. Keep the printable dimensions and part relationships intact.

Run these from the repository root with Node on PATH. Use Blender 5.2, or `pip install bpy` and plain Python as shown. Each command overwrites only the pictures you name.

```sh
python art/render_workshop_icons.py --model comb
python art/render_pictures.py relay banner
python art/render_site.py title small toys
python art/make_desktop.py
```

The first writes `docs/icons/comb.png` for the website and `art/puzzles/comb.png` for the readme. Add one `[data-icon=comb]` line for the icon beside the others in [workshop.css](../docs/workshop.css). Without it the puzzle shows the cube. Add `--icons` to leave the readme picture alone. The second makes the readme's animation, its Workshop banner, the link preview and the pictures in the research notes. The third makes the website's sky, page clouds, title, toys and button symbols. The fourth makes the cube, the page icon and the pixel font. Everything shares [style.py](../art/style.py) for the palette, windows and lettering and [studio.py](../art/studio.py) for the plastic, lights and camera.

With Blender installed, put `blender -b --factory-startup -noaudio --python-exit-code 1 --python` in place of `python` and ` -- ` before the options.

## Show a physical solution

Use the same solids for the preview, walkthrough and export. In [the player](../docs/player.js), fit the camera to the entire motion, including lifted parts, once. Preserve the player's orbit and zoom between steps. Use a top view for alignment and a low angle to expose stacked parts. Highlight the moving piece and give one short, specific instruction per step. Check intermediate poses for collisions. Respect reduced motion and make every step inspectable while paused.

## Give every puzzle a one-page play guide

Put **Print how to play** beside **How to play**. Aim for four numbered steps. Give each step one job. Show the player how to set up, what to move, what to watch for and how to tell when they have won. Use the names or symbols visible in the pictures. Say “Slide the bar one square” instead of describing an axis constraint.

Draw the actual puzzle they chose. Pair the starting view with its goal or one useful move. When revealing the final arrangement would spoil the puzzle, show the shape to make or the action to try. Leave the worked answer in **How to solve**. Keep print advice and controls off the handout. Check that the heading, challenge identity, steps and pictures stay together on one page in grayscale at both A4 and Letter sizes.

## Review before publishing

- Inspect screenshots at 320 and 390 px, a tablet width and a desktop width. Check the longest names, expanded controls, error states and selected icons for clipping. Title bars clip rather than wrap. Keep captures in memory or remove temporary copies after review.
- Compare start, win, a mid-move pose and the print plate. Identify what each printed part does during play. Try Play, Pause, Previous, Next, scrubbing, orbit, zoom and reset. Check the last step against the stated win.
- For reusable kits, inspect the [challenge PDF](../docs/challenge-pdf.js) at actual size and in grayscale. Keep a single US Letter page with selectable text, quiet margins, a navy heading and aligned Start and Win panels. Match diagram orientation to the tray. Leave out solutions. Check the densest board, longest settings and footer for overlap.
- Run `node test_player.js` and `node test_pdf.js`. Report digital checks and physical trials separately.
