# A thread turns a maze into its unfolding

Status: points 1 to 9 are accepted by Lean, point 10 is a written proof. Read a second time, with repairs listed at the end. The place of this note among string, wire, hinges and paper is in [soft_parts.md](soft_parts.md).

Tie a thread to the start of a maze and walk with the other end. Without the thread the maze remembers only your place. With it the maze remembers your whole way, except for detours that you walked back. In a maze without loops a long thread adds nothing, because there is only one taut way to each place. A short thread only keeps the walker near the start. With one loop the thread counts turns, and with more loops the number of states grows exponentially with the length. Every real thread is finite. So in a finite maze each single one can be replaced by a finite box of sliding solids, but no one finite box replaces all lengths.

A string around posts is the same thing. Each way around a post is a corridor.

## The theorem

All statements are in [WindingString.lean](../../proofs/WindingString.lean). The words mechanism, play, alike and small are those of [Motion.lean](../../proofs/Motion.lean).

A state says how the thread lies, as a list of ways from the tied end to the walker. The walker goes on, or steps back and takes the thread in, or slack appears or disappears anywhere. Pulling gives the taut shape, which never goes a way and straight back.

1. **One taut shape** (Lean, `one_taut_shape`). The order in which slack is pulled out does not matter.
2. **The thread is the unfolding** (Lean, `thread_is_unfolding`). Take any maze, any start and any supply of thread. The mechanism is exactly the puzzle whose positions are the taut walks that fit the supply, where a move adds or removes the last way. Plays with k changes of the taut shape match solutions with k moves, in both directions.
3. **Every walk counts** (Lean, `routes_are_walks`). With endless thread, k moves from the start reach a taut shape exactly when some walk of k ways in the maze cancels to it. So "come back with the thread free" asks for a closed walk that cancels completely.
4. **Exact prices** (Lean, `price_needed`, `price_enough`, `price_from_home`). Two taut threads share a piece at the tied end. The fewest moves from one to the other are all ways outside the longest shared piece. To free a taut thread of length k takes k moves.
5. **A lamp is enough** (Lean, `lamp_tells_all`). Let no corridor return to its own start and no two corridors join the same places. Show only the place of the walker and a lamp for "the thread is free". Any two different taut shapes can still be told apart by play.
6. **Nothing exactly without a loop** (Lean, `nothing_iff_no_loop`). In such a maze with finitely many corridors, endless thread plays like a finite mechanism exactly when the walker can reach no loop.
7. **Exact size** (Lean, `thread_size`, `count_closed`). Take a maze as in point 5. Let d+1 ways leave from every place and let the thread reach L corridors. A mechanism that plays the same with the lamp of 5 needs at least N states, and N are enough. Here N = 2L+1 for d = 1 and N = ((d+1)d^L - 2)/(d-1) for d at least 2.
8. **Posts** (Lean, `one_post`, `posts_size`). Around one post with three marks a thread that reaches L marks has exactly 2L+1 states. Around n posts a string of at most L turns has the N of point 7 with d = 2n-1, when its shape is seen. Its states are the vertices of the tree with 2n branches at every vertex, up to distance L.
9. **Unseen turns are worth nothing** (Lean, `dark_is_switch`). If the player sees only the lamp and not the walker, the thread is worth one switch with two positions. This holds for every maze and every length, if at least one corridor leaves from the start and the thread is long enough for it.
10. **One thread is not two** (written). Two separate strings around two posts, with both turns seen, are not alike to one thread whose shape is seen, in any maze. Turn the first, turn the second, turn the first back, turn the second back. This returns to the start in four moves, and no move takes back the one before it. In the unfolding each move that does not take back the one before it goes one further from the start of the play, by point 4, so such a play never returns.

The comparison with solids needs one more theorem, [the bridge from finite mechanisms to boxes](soft_parts.md#the-bridge). The thread can be reversed (`thread_fair`) and a bounded one in a maze with finitely many corridors is small (`short_is_small`). So a thread of length L does nothing that a closed box of sliding solids without a latch can't do. One thread does the work of N states, and N grows exponentially with L once there are two loops. This is a count of states and not of parts. For m hidden solids with q places each the count only asks that q^m is at least the number of states that look the same. So it does not exclude about L log(d) / log(q) parts. Lean has this growth for mazes with the same number of ways at every place. For other connected mazes with at least two loops it is the standard fact that two loops at one place can be walked in any order, and each order gives its own taut walk.

## Why it works

Pulling cancels neighbors that are opposite. Cancelling at the end of a taut walk is reversible, and this gives one taut form. A step of the walker then adds a way to the taut form or removes one. Slides do not change it.

For the lamp, suppose two states play alike. The fewest moves to a free thread are the length of the taut shape, so both have the same length. Go one move towards freedom from the first state. The second state has to answer with one move to the same place at the same new length. So both last ways join the same places, and they are equal. Repeat this until the thread is free.

A loop can be shortened until walking it twice in a row needs no turning back. Then there are taut walks of any length, and all of them play differently. Without a loop no way is used twice in a taut walk, so there are only finitely many.

In the dark every bound thread can be freed by moves that show no change until the last one. So all bound states look and play the same.

## What was known

- The taut walks of a graph form the tree that covers it, and each walk has one taut form. This is standard, see [Stallings, Topology of finite graphs](https://doi.org/10.1007/BF02095993). Only the record of this paper was seen in the search. The Lean proof is self-contained.
- [Kim, Bhattacharya and Kumar](https://www.lehigh.edu/~sub216/local-files/tethered_robot_ICRA14_a2c0f.pdf) plan for a robot on a cable. Their states are a place and a reduced word, and a second step removes the states for which the cable is too short. [A later paper](https://arxiv.org/abs/2512.07303) links all positions of such a robot to the universal cover of the room. Of the first a summary of the method was read, of the second the abstract.
- [Demaine and others, Picture-Hanging Puzzles](https://arxiv.org/abs/1203.3602), Theorem 3: for every rule of the form "falls when these sets of nails are pulled" one string around the nails obeys it. A rule with a circuit of depth d of two-input gates needs length at most c^d. Theorem 6: almost all such rules need exponential length. These statements were read, the proofs were not. So one string can carry every rule in which pulling more nails never hangs the picture again. There the string rests and the nails move. Here the nails rest and the string moves.
- No earlier result was found for the exact number of states in point 7 or for points 5, 6 and 9. The search covered this repository and a few web searches on tethered robots, string puzzles and covering graphs.

## What is not covered

The thread has no thickness, no friction and no knots with itself, and it may lie across itself. A thread with thickness is the subject of [thick_rope.md](thick_rope.md). Length is counted in corridors, so a thread that takes a corner tightly and saves a little is not modelled. The posts stay in place, the tied end stays tied, and the walker never lets go of the other end. Slack is pulled through the whole maze without rubbing, and a real thread that lies around many corners does not do that. The comparison with solids uses [the bridge](soft_parts.md#the-bridge), which is a written step between two Lean files.

## For a designer

The building block is a tied thread on the traveller, with an exit that opens only for a free thread. A flat maze with two loops becomes a deep puzzle with no added parts. The player sees the exit all the time and can reach it at once, but not with a free thread. Two warnings follow from the theorems. A thread in a maze without loops is decoration. And in an open maze the solution is always the same, go back the way you came. So the way back must be blocked or hard to remember.

A combination to try: a thread in a maze with two loops and one latch that closes a corridor behind the traveller. A thread that lies through the closed corridor can't be freed by any other walk, since by point 4 the way to freedom leads back through every corridor of the taut thread. So a button deeper in the maze has to open the corridor again. The traveller must go on to the button, which winds up more thread, and then take everything back. A wrong way around a loop can close the corridor that leads to the button.

## Open

- **A post that can be pulled.** Let the traveller also lift and lower one post. A thread around a lifted post comes free. Is the number of states that differ still exact for each length? First step: one post, L at most 4, list the states and compare them by play.
- **Two threads in one maze.** Two travellers with two threads that may cross freely have the product of both unfoldings. What is left when they can't pass over each other? First step: a ring with two travellers and no crossing.
- **Mazes where the ways out differ.** Point 7 needs the same number of ways at every place. In general the number is the count of walks without turning back, which a matrix gives. First step: state it for a row of n posts crossed from two sides.

## Second reading

Every definition and main statement was compared with this note, and the file was run again. It has no gaps and uses only the three usual axioms. The program `lab/soft_parts.py` listed all ways in which the thread can lie, slack included, in the ring of three places (L up to 4) and in four places that are all joined (L up to 3). It counted the states that some play can tell apart. The numbers are those of point 7, and with the lamp alone there are 2, as in point 9.

| Claim | Verdict |
| --- | --- |
| 1 to 6, 8 | Right. The loop in point 6 is a taut round trip, so a dead end is not mistaken for a loop. |
| 7 `thread_size` | Right. The condition of point 5 was missing in the text. |
| 9 `dark_is_switch` | Right after repair. It needs a corridor at the start and thread for it. |
| 10 two strings | Right as a written proof. |
| "In a maze without loops this adds nothing" | Right after repair. A short thread also keeps the walker back. Lean says that finitely many states are enough. That they are the places is the remark on the single taut way. |
| "It saves parts" | Overstated. The theorem counts states. The sentence now says so. |

Checked in the sources: both theorems on hanging pictures, and the abstract of the later paper on tethered robots. Not checked: the theorems of Kim, Bhattacharya and Kumar beyond the summary.
