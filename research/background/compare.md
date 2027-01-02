# Checking transfer between two finite mechanisms

Can two puzzles admit precisely the same successful records while one has an extra hidden route? [The checker](../../lab/compare.py) answers this for a selected record format and a fixed set of resource limits. It returns a cheapest distinguishing record in each direction where one exists. It also finds a cheapest common success. The [atlas](atlas.md) explains how these three witnesses distinguish a change in the optimum from a change visible only on slower solutions.

## Run the examples

From the project root use Python 3.10 or newer. All commands use the standard library and print to the terminal.

```powershell
python -B lab/compare.py --example tracks
python -B lab/compare.py --example tracks --width 2
python -B lab/compare.py --example click
python -B lab/compare.py --example click --observe
python -B lab/compare.py --example soundings --budget 7 7
python -B -m unittest lab.test_compare
```

| Experiment | Cheapest common | Left only | Right only |
|---|---:|---:|---:|
| Reference tracks 3251 / 4132 against the same stack plus 32 | 30 | 36 | None |
| Same, every band doubled | 60 | 70 | None |
| Same, width 10 | 300 | 342 | None |
| Latches, commands alone | 1 | None | None |
| Latches, command and reply | None | 1 | 1 |
| Soundings, limits (7,7) | None | None | 1 |

The [track experiment](../boards/discriminators.md) stops at first exit. At width greater than one a full crossing costs the width. A short probe costs two, preserving the current joint position exactly when every track has an opening in that direction. The doubled witness uses one upward probe. The [tests](../../lab/test_compare.py) also expand each original edge into two unit edges and replay the 70 beats on all three paths separately. The [stretch argument](stretch.md) justifies using compressed commands at other widths.

For Soundings a single pass may spend (1,11), (3,9), (9,3) or (11,1). The right device also permits (5,9) and (7,7). A budget of (7,7) exposes that extra route. Requiring **two independent passes under one aggregate budget** hides the difference. Each coordinate totals at most 22, so checking all 529 integer pairs in the square from 0 through 22 settles every upper budget for this two-pass example.

## Describe another pair

Save a JSON object as a file and pass its path to `python -B lab/compare.py`, or pipe the object to `python -B lab/compare.py -`. Here a hidden seating motion consumes one unit, leaving enough for the turn. Both mechanisms can finish at cost three, but with different replies.

```json
{
  "budget": [2], "costs": {"turn": 3}, "observe": true,
  "left": {
    "start": ["free"], "goal": ["open"],
    "edges": [["free", null, "seated", [1]], ["seated", "turn", "open", [1], "click"]]
  },
  "right": {
    "start": ["free"], "goal": ["open"],
    "edges": [["free", "turn", "open", [2], "quiet"]]
  }
}
```

Each edge lists source, command and target. A fourth entry gives resource use, defaulting to zero in every budget coordinate. A fifth gives a reply string, defaulting to the empty string. All names are nonempty strings. A null command is silent and carries no reply. Multiple starts, edges or goals express alternatives. A record succeeds if **some** run can end at a goal. Remove outgoing goal edges to enforce first arrival. Missing edges forbid the command on that run. Model a blocked attempt explicitly if it gives feedback.

The optional fields `budget`, `costs` and `observe` default to no resource dimensions, unit price per visible command and hidden replies. Budgets, spends and prices are nonnegative integers. The command price is shared across machines. Only resource consumption may vary by route. With observation enabled each record element contains both command and reply.

## Read the result and check the bound

`left_only`, `right_only` and `both` each contain a cost and replayable record or null for an impossible class. An empty record can itself win. `equal` means both differences are empty. `right_extension` applies only when every right success also succeeds on the left and some right success exists. Compare the left-only and common minima to distinguish a higher minimum, loss of some fastest records, loss of slower records alone or invisibility.

Expand each state by its remaining resources. Before the first command and after every command, include every state reachable by silent moves within budget. By induction each subset contains exactly the possible outcomes of its record. Pair the left and right subsets, advancing by every record element available on either side. An empty component stays empty. The all-empty pair can be discarded. Dijkstra search ranks pairs by command cost, then record length, and exhausts the reachable graph. Equal pairs admit exactly the same future continuations. This proves both the minimum witnesses and every absence claim.

With n states across both machines and budget entries bᵢ, there are at most 2 raised to the power n∏(bᵢ+1) paired subsets. Large budgets and hidden branches can make this impractical. A separate regression enumerates all 4,096 ordered pairs of two-state, one-command machines with one fixed start and arbitrary edges and goal sets. Direct simulation at lengths zero through fifteen suffices because at most sixteen subset pairs exist. All three minima matched in every case.

These are existential finite records. Reply comparison concerns possible observations. It gives no guarantee a player can force the distinguishing response. [Branch control](control.md), [replacement inside another assembly](replacement.md), route multiplicities, continuous realization and unequal hidden scalar prices require separate analyses. Equality at one fixed budget alone says nothing about equality at another.
