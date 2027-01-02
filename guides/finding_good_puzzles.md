# Find a puzzle worth building

Read this before you start a new puzzle. It collects what blind judging has taught us, so nobody spends days on something people will not want to pick up. The scores behind it are in [the puzzle ranking](../research/puzzles/puzzle_ranking.md).

## Test the idea first

Do this before you write a solver, print parts or checks.

1. Say the goal in one short sentence with no rule in it. "Get the key off the ring" passes. "Turn every tile with at most four off the tray" fails.
2. Make two rough pictures from simple shapes: the start and the solved state.
3. Show them with no text to someone who has not heard the idea. Ask what the goal is and what they would move.
4. Stop if they cannot name the goal. Change the object, not the instructions.
5. Ask whether they want it, and score it beside the Rubik's Cube. Go on at 6 or more out of 10. From 5 to 6, make one fix and ask again. Below 5, move to another idea.

## Then search the theory

Do this once you have something people want to free, fix or finish, and before you design the mechanism. The theory can make a puzzle deeper, show that a plan cannot work, or point to a kind of puzzle nobody has made.

1. Open [the map of the theory](../INDEX.md) and search it: `python -B lab/index.py packing`. Use one or two words for the goal, the motion or the obstacle, such as `trapped`, `escape`, `lock`, `hidden`, `one-way`, `loop`, `tray` or `rolling`. Every word must match, so start with one. The entries most useful for puzzles come first, and [the list of everyday words](../index/plain_words.md) shows which words lead to them.
2. Pick two or three results that change the design. Look for one that adds depth, one that rules something out, and an open question your puzzle could explore. Read each with `--show NAME`, and check its status and limits.
3. Write in the puzzle's README which results it uses and where each one sits in the parts. If none fits, say so. A good puzzle without a theorem is still good.
4. Return to the two pictures. If the theory changed the goal or made it harder to see, go back to the clear version.

Two examples:

- [Stopper](../lab/engine/stopper/README.md), the best score so far, rests on a distinction from the [packing notes](../research/background/packing.md): whether pieces fit, and whether there is a way in. One of its boxes has 8 finished packings on paper, and only one can be built through the lid. The goal stayed "close the box", and the theory supplied the trap.
- [Flush Cube](../lab/flush-cube/README.md) uses a published result on rules between pairs, from the paper listed as `solution_graphs`. If every bar has only two stops and the rules join two bars at a time, any solution that can be reached needs each bar to move at most once. That is always too easy, so each bar has at least three stops.

## Check the idea

Every answer below should be yes.

| Question | Why it matters |
| --- | --- |
| Is something trapped, broken, mixed up or unfinished at the start? | People want to put it right without being told. |
| Do the start and solved pictures look clearly different? | If they look alike, winning means nothing. |
| Does the object itself enforce every rule? | A rule on paper is forgotten, or broken by accident. |
| Can you see what stops a move? | Hidden causes turn play into random pushing. Showing every maze at once is as bad: it reads as clutter. Use few, bold parts, and colour each blocker like the piece it belongs to. |
| Does it take real choices, with wrong turns you can learn from? | A long corridor is a chore, and a short one is over in a minute. |
| Does careless play fail? Try random moves, and the one obvious push. | If shaking or shoving often solves it, there is no puzzle. |
| Can the player see enough to plan? | In Dials the lower disc is mostly hidden, so players ran into dead ends they had no way to foresee. |
| Does everything stay in place until the win? | In Dials the loose pin fell out during play. Judges also worried about open balls, knobs and pegs. Hold each part until it reaches the exit. |
| Is there a next challenge after the first solve? | One short answer wears out fast. |
| Can you start and reset it without a card? | Setup is the first thing a player meets. |

## Why the weak ones failed

| Puzzle | What went wrong | Lesson |
| --- | --- | --- |
| Toggles | The real rule is printed on a strip. Only one pattern of turns works. | If the rule needs reading, build it into the parts or drop it. |
| Loop | Start and solved look the same, and "one loop" cannot be felt. | Use a goal that can be seen or touched, like a train that runs all the way round. |
| Quilt, Breakwater | The goal is an arbitrary pattern on a card. | Make the finished state a picture or shape worth having. |
| Ferry | The thing you move is an empty square. | Give the player an object to bring home. |
| Crossgrain | It looks finished at the start, and a limit on loose tiles is never enforced. | Start from visible disorder. |
| Blackout | Nothing shows that blocking light is the goal, and play is trial and error. | Let progress show while you play. |
| Dials, first design | 73 crossings along one path. | Count decisions, not moves. |
| Flush | Level bar ends are not much of a reward. | Let something open, drop out or become whole. |
| Sinkers | Clear once the solved state is shown, but people see the Tower of Hanoi. | Clear is not enough. Ask whether anyone wants it. |
| Crosstown | The link between its parts is the idea, and a still picture cannot show it. | The key idea must be visible. |
| Cageball, Tumble | A frame or bar covers the picture you are trying to complete. Thinner bars did not save Cageball. | Never hide the goal behind the mechanism. |
| Give Way | Two things move, the knobs and the whole slab, and only one of them looks as if it can. | Everything that moves must look as if it moves. |
| Flower Bed, green lawns | Fixed blocks were painted as brightly as the flowers, so they looked like part of the goal. | Keep bright colours for what moves and what wins. Make the rest plain. |
| Flower Bed, second version | To make it easier, only a few petals were moved at the start. The start and solved pictures then looked the same, and it scored 3.7. | Show a start that is plainly broken, even for the easy level. |
| Trapdoor | Four maze plates lie open on top, and nobody can tell which parts are theirs to move. | Cover the works. Show the handles and the goal. |
| Ring on a maze post | One ring and one maze. Clear, and finished after one solve. | A clear goal still needs depth, or a second challenge. |
| Tilt cube | The balls are small and nothing suggests tipping. | Show what moves as large and loose. |
| Punchcard | The parts follow the rules exactly, but all six judges saw a machine part. The card, its best idea, looks like one more strip. | A universal mechanism still needs an object around it. Show the part that makes it special, and free or open something worth having. |
| Gear Maze, Heartbreak | Solved almost at once. | Check the depth before you model the parts. |

Two habits caused most of this. We started from a theorem and looked for an object to carry it, so the goal made sense only to someone who knew the theorem. And we built the solver, parts and checks before anyone saw a picture. Start from an object people already want to fix, free or open, then find the theorem that makes it deep.

A general construction is an ingredient. Punchcard shows it: a program turned a list of rules straight into parts that follow them, and judges gave it 4.1 overall and 3.2 for how obvious the goal is. The list of rules says nothing about what the player wants. Combine several theories, try a picture, have it judged, change it, and only then build. [The tools in lab/manifest](../lab/manifest/README.md) help with the step after the idea. They turn rules into parts, lay out dials that must touch, and search for deep rules.

## What the good ones share

- **Stopper:** the clearest of all, 9 for obvious. An empty box, loose blocks, and a lid that must end up flat. Everyone knows the goal at once, and one false way to pack it gives the depth.
- **Freewheel, Shape Snake:** something is mixed up or broken, and the finished form is easy to recognise.
- **Key Bunch, Latchkey:** something is trapped, and the object looks like a thing people know. When all but one key were painted grey, the grey ones blurred together. Colour every piece the player has to tell apart.
- **Landslide:** a star coin is shut in a box, and a cup with the same star waits outside. The matching shapes state the goal without a word. It beat Sliders by nearly two points with much the same bars, because something gets out.
- **Flush Cube:** the same goal as Flush, which scored 3.9, but here the plates close up a cube. It scored 5.9. A whole shape is a better reward than a row of level ends, but two judges still asked for more: a picture that comes together, or a lid that pops open.
- **Drawers:** the first version scored 5.4. With a ruby in a barred drawer inside something that looks like furniture, it scored 6.6 and every judge named the goal. The mechanism is the same kind. The treasure and the familiar object made the difference.
- **Dials, rebuilt:** branches and dead ends with 21 crossings scored 6.0, where the single path with 73 scored 4.6 from the same judges. Fewer moves with real choices made it deeper. A regular web and horned gates took it from 5.7 to 6.2 with the same judges. Five of six still could not tell that the horns are the exit. Paint the way out the same colour as the thing that leaves. A loose pin could also be lifted straight out, so now a foot below and a screw cap above hold it until it reaches the exit.
- **Loom, with fish:** the plain maze card in a frame scored 4.4, and a fish to free and bring to its pond scored 6.4 from the same judges. The moves did not change. Give the piece a character and a home. Do not overdo it: two judges thought the fish looked made for toddlers, so match the style to the difficulty.
- **Broken Heart, Snake Cube, Caged Bird:** the three best ideas so far, 7.3 to 7.6 from rough pictures. Each is a familiar thing that is plainly broken or trapped: a heart, a snake, a duck. The theory was chosen for the object, not the other way round.
- **Moonlock, with a gem:** it rose from 5.5 to 6.6 with the same judges when a gem was put under the lid. Opening something is more fun when there is something inside.
- **Lantern:** there is a small reward at the end. A marble falls out.
- **Moonlock:** scored 4.1 from its start picture and 6.1 once people saw the lid come off. Show the win.

## On the screen

- Let people drag a part, and let it stop where the plastic would stop it. If you use buttons, offer "turn until it stops" beside the single step. In Dials, 62 of 68 turns ended at a stop, and the extra presses were what people called dull.
- Do not do the thinking for the player. Stopper turns each block for you, and Key Bunch offers a button for the gold key the moment it is free, so people can win by watching the buttons. Let players try wrong moves and see them fail.
- Show what a button will do before it is pressed. "Way 1 of 4" says nothing. A ghost of the part in its new place does.
- Give each part a fixed row of buttons in its own colour. A list that reshuffles after every move is a chore.
- Count moves the same way on the card and on the counter.
- When a move fails, name the part that blocks it. Players praised that.
- Have someone play it before it goes live. Pictures did not show that Dials takes 60 presses.

## Keep the judging fair

- Use fresh judges each time. Give them pictures before text, and no names.
- Show the start and solved states side by side. The solved picture must show the win plainly: the key fully out, the lid fully off.
- Include the Rubik's Cube and two puzzles that were judged before. If those move, the judges changed and not the puzzle.
- Treat differences under about one point as noise. One puzzle ranged from 5.4 to 7.8 over four rounds, so use six judges for a decision that matters, two in each role. Two groups of three agreed within half a point on eight puzzles.
- Language models have done all the judging so far, from pictures and on screen. They can rule out an unclear idea. Only people with a print in hand can show that one is good.

After each round, add what it taught to this page. Change a lesson that turns out wrong.
