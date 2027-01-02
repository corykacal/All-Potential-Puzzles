# Find a puzzle worth building

Read this before you start a new puzzle. It collects what blind judging has taught us, so nobody spends days on something people will not want to pick up. The scores behind it are in [the puzzle ranking](../research/puzzles/puzzle_ranking.md).

## Test the idea first

Do this before you write a solver, print parts or checks.

1. Say the goal in one short sentence with no rule in it. "Get the key off the ring" passes. "Turn every tile with at most four off the tray" fails.
2. Make two rough pictures from simple shapes: the start and the solved state.
3. Show them with no text to someone who has not heard the idea. Ask what the goal is and what they would move.
4. Stop if they cannot name the goal. Change the object, not the instructions.
5. Ask whether they want it, and score it beside the Rubik's Cube. Go on at 6 or more out of 10. From 5 to 6, make one fix and ask again. Below 5, move to another idea.

Every answer below should be yes.

| Question | Why it matters |
| --- | --- |
| Is something trapped, broken, mixed up or unfinished at the start? | People want to put it right without being told. |
| Do the start and solved pictures look clearly different? | If they look alike, winning means nothing. |
| Does the object itself enforce every rule? | A rule on paper is forgotten, or broken by accident. |
| Can you see what stops a move? | Hidden causes turn play into random pushing. Showing every maze at once is as bad: it reads as clutter. Use few, bold parts, and colour each blocker like the piece it belongs to. |
| Does it take real choices, with wrong turns you can learn from? | A long corridor is a chore, and a short one is over in a minute. |
| Does careless play fail? Try random moves, and the one obvious push. | If shaking or shoving often solves it, there is no puzzle. |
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
| Punchcard | The parts follow the rules exactly, but all six judges saw a machine part. The card, its best idea, looks like one more strip. | A universal mechanism still needs an object around it. Show the part that makes it special, and free or open something worth having. |
| Gear Maze, Heartbreak | Solved almost at once. | Check the depth before you model the parts. |

Two habits caused most of this. We started from a theorem and looked for an object to carry it, so the goal made sense only to someone who knew the theorem. And we built the solver, parts and checks before anyone saw a picture. Start from an object people already want to fix, free or open, then find the theorem that makes it deep.

## What the good ones share

- **Stopper:** the clearest of all, 9 for obvious. An empty box, loose blocks, and a lid that must end up flat. Everyone knows the goal at once, and one false way to pack it gives the depth.
- **Freewheel, Shape Snake:** something is mixed up or broken, and the finished form is easy to recognise.
- **Key Bunch, Latchkey:** something is trapped, and the object looks like a thing people know. When all but one key were painted grey, the grey ones blurred together. Colour every piece the player has to tell apart.
- **Landslide:** a star coin is shut in a box, and a cup with the same star waits outside. The matching shapes state the goal without a word. It beat Sliders by nearly two points with much the same bars, because something gets out.
- **Flush Cube:** the same goal as Flush, which scored 3.9, but here the plates close up a cube. It scored 5.9. A whole shape is a better reward than a row of level ends, but two judges still asked for more: a picture that comes together, or a lid that pops open.
- **Drawers:** the first version scored 5.4. With a ruby in a barred drawer inside something that looks like furniture, it scored 6.6 and every judge named the goal. The mechanism is the same kind. The treasure and the familiar object made the difference.
- **Dials, rebuilt:** branches and dead ends with 21 crossings scored 6.0, where the single path with 73 scored 4.6 from the same judges. Fewer moves with real choices made it deeper.
- **Loom, with fish:** the plain maze card in a frame scored 4.4, and a fish to free and bring to its pond scored 6.4 from the same judges. The moves did not change. Give the piece a character and a home. Do not overdo it: two judges thought the fish looked made for toddlers, so match the style to the difficulty.
- **Lantern:** there is a small reward at the end. A marble falls out.
- **Moonlock:** scored 4.1 from its start picture and 6.1 once people saw the lid come off. Show the win.

## Keep the judging fair

- Use fresh judges each time. Give them pictures before text, and no names.
- Show the start and solved states side by side. The solved picture must show the win plainly: the key fully out, the lid fully off.
- Include the Rubik's Cube and two puzzles that were judged before. If those move, the judges changed and not the puzzle.
- Treat differences under about one point as noise. One puzzle ranged from 5.4 to 7.8 over four rounds, so use six judges for a decision that matters, two in each role. Two groups of three agreed within half a point on eight puzzles.
- Language models have done all the judging so far, from pictures. They can rule out an unclear idea. Only people with a print in hand can show that one is good.

After each round, add what it taught to this page. Change a lesson that turns out wrong.
