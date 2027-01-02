"""Test whether a trick box is fair: can a careful player always win?

A box is a finite table. Every line says where a push leads. A push that is not listed is blocked
and changes nothing. Hidden parts belong to the state, so two boxes that differ only inside are two
starts of one table.

    box Coin in the lid
    state left   look=shut start
    state right  look=shut start
    state out    look=open goal
    state pit    look=shut
    left  tip_left  -> out
    left  tip_right -> pit
    right tip_right -> out
    right tip_left  -> pit
    window peephole left

`look` is what the player sees. `start` marks the states in which play may begin. A `window` line
offers a window and lists the states in which it shows something. Windows are not part of the box.
The program finds the fewest of them that make it fair.

Use:  python -B lab/hidden_box.py                 all examples
      python -B lab/hidden_box.py FILE            one box from a text file
      python -B lab/hidden_box.py --example NAME --plan

The definitions and proofs are in research/observation/fair_boxes.md and proofs/FairBoxes.lean. The
time grows like 2^N for N states, so the program is for small boxes.
"""

import argparse
from itertools import combinations

LIMIT = 200_000  # most sets of states that one search may visit


class Box:
    def __init__(self, name, states, pushes, go, look, start, goal, windows=None):
        self.name, self.states, self.pushes = name, list(states), list(pushes)
        self.go, self.look = dict(go), dict(look)
        self.start, self.goal = frozenset(start), frozenset(goal)
        self.windows = dict(windows or {})
        known = set(self.states)
        used = {s for s, _ in self.go} | set(self.go.values()) | self.start | self.goal
        for shown in self.windows.values():
            used |= set(shown)
        if used - known:
            raise ValueError(f"unknown states: {sorted(used - known)}")
        if not self.start or not self.goal:
            raise ValueError("a box needs a start and a goal")
        self.alive = self._alive()

    def step(self, push, state):
        return self.go.get((state, push), state)

    def _alive(self):
        """The states from which the goal can be reached."""
        found, grew = set(self.goal), True
        while grew:
            new = {s for (s, _), t in self.go.items() if t in found} - found
            found |= new
            grew = bool(new)
        return frozenset(found)

    def distance(self, state):
        """Fewest pushes to the goal when everything can be seen, or None."""
        seen, edge, n = {state}, {state}, 0
        while edge:
            if edge & self.goal:
                return n
            edge = {self.step(m, s) for s in edge for m in self.pushes} - seen
            seen |= edge
            n += 1
        return None

    def reached(self):
        seen, todo = set(self.start), list(self.start)
        while todo:
            s = todo.pop()
            for m in self.pushes:
                t = self.step(m, s)
                if t not in seen:
                    seen.add(t)
                    todo.append(t)
        return seen

    def traps(self):
        """Pushes that can really happen and that lose a goal which could still be reached."""
        live = self.reached() & self.alive
        return [(s, m) for s in self.states if s in live for m in self.pushes
                if self.step(m, s) not in self.alive]

    def goal_seen(self):
        return not ({self.look[s] for s in self.goal} &
                    {self.look[s] for s in self.states if s not in self.goal})

    def _back(self, counts):
        """Is there for every push one push that takes it back, in all cases that count?"""
        return all(any(all(self.go.get((t, b)) == s
                           for (s, p), t in self.go.items() if p == m and counts(s, t))
                       for b in self.pushes) for m in self.pushes)

    def reversible(self):
        return self._back(lambda s, t: True)

    def take_back(self):
        """Can every push be taken back, except traps and the final push into the goal?"""
        return self._back(lambda s, t: t in self.alive and t not in self.goal)

    def with_windows(self, chosen):
        """The same box with some of the offered windows, given by name."""
        shown = [frozenset(self.windows[w]) for w in chosen]
        look = {s: (self.look[s], tuple(s in w for w in shown)) for s in self.states}
        return Box(self.name, self.states, self.pushes, self.go, look, self.start, self.goal,
                   self.windows)

    def painted(self, colour):
        look = {s: (self.look[s], colour.get(s)) for s in self.states}
        return Box(self.name, self.states, self.pushes, self.go, look, self.start, self.goal)


def answers(box, push, belief, feel=True):
    """Sort the states of a belief by the answer to a push. Returns answer -> new belief."""
    parts = {}
    for s in belief:
        t = box.step(push, s)
        a = ((s, push) in box.go, box.look[t]) if feel else box.look[t]
        parts.setdefault(a, set()).add(t)
    return {a: frozenset(p) for a, p in parts.items()}


def first_looks(box):
    parts = {}
    for s in box.start:
        parts.setdefault(box.look[s], set()).add(s)
    return [frozenset(p) for _, p in sorted(parts.items(), key=lambda x: str(x[0]))]


class Solution:
    """The fewest pushes that surely win from every belief that can occur, and the best plan.

    Round n finds the beliefs from which n pushes are surely enough. A belief that no round finds
    is lost. The lost beliefs are the proof that no plan works."""

    def __init__(self, box, feel=True, beliefs=None):
        self.box, self.feel = box, feel
        self.first = first_looks(box) if beliefs is None else list(beliefs)
        self.next = {}
        todo = list(self.first)
        while todo:
            k = todo.pop()
            if k in self.next:
                continue
            if len(self.next) >= LIMIT:
                raise MemoryError("too many sets of states for this small program")
            moves = {}
            if k <= box.alive and not k <= box.goal:
                for m in box.pushes:
                    parts = answers(box, m, k, feel)
                    if all(p <= box.alive for p in parts.values()) and set(parts.values()) != {k}:
                        moves[m] = parts
                        todo.extend(parts.values())
            self.next[k] = moves
        self.cost = {k: 0 for k in self.next if k <= box.goal}
        self.best, n, grew = {}, 0, True
        while grew:
            n, new = n + 1, {}
            for k, moves in self.next.items():
                if k not in self.cost:
                    for m, parts in moves.items():
                        if all(p in self.cost for p in parts.values()):
                            new[k] = m
                            break
            self.best.update(new)
            self.cost.update({k: n for k in new})
            grew = bool(new)

    def fair(self):
        return all(k in self.cost for k in self.first)

    def pushes(self):
        return max(self.cost[k] for k in self.first) if self.fair() else None

    def plan(self, belief, indent=""):
        """The plan from one belief as lines of text."""
        names = ", ".join(sorted(belief))
        if belief <= self.box.goal:
            return [f"{indent}done"]
        m, parts = self.best[belief], self.next[belief][self.best[belief]]
        lines = [f"{indent}push {m}   (it may be: {names})"]
        for a, p in sorted(parts.items(), key=lambda x: str(x[0])):
            if len(parts) > 1:
                said = (f"{'it moves' if a[0] else 'it is blocked'}, look {a[1]}" if self.feel
                        else f"look {a}")
                lines.append(f"{indent}  if {said}:")
                lines += self.plan(p, indent + "    ")
            else:
                lines += self.plan(p, indent)
        return lines

    def caught(self):
        """The lost beliefs. Together they prove that no plan works."""
        return {k for k in self.next if k not in self.cost}


def smallest_caught(box, feel=True):
    """A smallest set of starts that look alike and from which no plan surely wins."""
    for size in range(1, len(box.start) + 1):
        for group in first_looks(box):
            for part in combinations(sorted(group), size):
                if not Solution(box, feel, [frozenset(part)]).fair():
                    return frozenset(part)
    return None


def check_caught(box, family, feel=True):
    """Check a proof of failure without the solver. No set of the family is inside the goal. After
    every push some answer leaves a set of the family, or a state from which the goal is lost."""
    return all(not k <= box.goal and
               (not k <= box.alive or
                all(any(p in family or not p <= box.alive for p in answers(box, m, k, feel).values())
                    for m in box.pushes)) for k in family)


def fixed_list(box):
    """A shortest list of pushes that leads every start to the goal. The player only looks whether
    the goal is reached and stops then. Returns None if there is no such list."""
    stops = box.goal if box.goal_seen() else frozenset()
    won = (lambda k: not k) if stops else (lambda k: k <= box.goal)
    first = frozenset(box.start - stops)
    came, edge = {first: None}, [first]
    while edge:
        new = []
        for k in edge:
            if won(k):
                word = []
                while came[k]:
                    k, m = came[k]
                    word.append(m)
                return word[::-1]
            for m in box.pushes:
                t = frozenset(box.step(m, s) for s in k) - stops
                if t <= box.alive and t not in came:
                    came[t] = (k, m)
                    new.append(t)
        if len(came) > LIMIT:
            raise MemoryError("too many sets of states for this small program")
        edge = new
    return None


def fewest_windows(box, feel=True):
    """A smallest choice of the offered windows that makes the box fair, or None."""
    for size in range(len(box.windows) + 1):
        for chosen in combinations(sorted(box.windows), size):
            if Solution(box.with_windows(chosen), feel).fair():
                return chosen
    return None


def fewest_colours(box, feel=True, most=9):
    """The fewest colours behind one window that make the box fair, when every state may be painted
    freely. Returns (number, painting), or None when the box has too many states."""
    done = box.goal if box.goal_seen() else frozenset()
    live = [s for s in box.states if s in box.reached() & box.alive and s not in done]
    if len(live) > most:
        return None

    def paintings(i, used, k, colour):
        if len(live) - i < k - used:
            return
        if i == len(live):
            yield dict(colour)
            return
        for c in range(min(used + 1, k)):
            colour[live[i]] = c
            yield from paintings(i + 1, max(used, c + 1), k, colour)

    for k in range(1, max(1, len(live)) + 1):
        for colour in paintings(0, 0, k, {}):
            if Solution(box.painted(colour), feel).fair():
                return k, colour
    return None


def read_box(text):
    """Read the text format that is explained at the top of this file."""
    name, states, pushes, go, look, start, goal, windows = "box", [], [], {}, {}, [], [], {}
    for number, line in enumerate(text.splitlines(), 1):
        words = line.split("#")[0].split()
        if not words:
            continue
        if words[0] == "box":
            name = " ".join(words[1:])
        elif words[0] == "state" and len(words) > 1:
            s = words[1]
            if s in states:
                raise ValueError(f"line {number}: state {s} appears twice")
            states.append(s)
            look[s] = "-"
            for w in words[2:]:
                if w.startswith("look="):
                    look[s] = w[5:]
                elif w == "start":
                    start.append(s)
                elif w == "goal":
                    goal.append(s)
                else:
                    raise ValueError(f"line {number}: unknown word {w}")
        elif words[0] == "window" and len(words) > 1:
            windows[words[1]] = words[2:]
        elif len(words) == 4 and words[2] == "->":
            s, m, _, t = words
            if (s, m) in go:
                raise ValueError(f"line {number}: push {m} at {s} appears twice")
            go[s, m] = t
            if m not in pushes:
                pushes.append(m)
        else:
            raise ValueError(f"line {number}: can't read {line.strip()!r}")
    return Box(name, states, pushes, go, look, start, goal, windows)


COIN = """
box Coin in the lid
# A coin sits in the left or the right pocket of a lid. Tipped to its own side it falls out.
# Tipped to the other side it drops into a pit for good.
state left   look=shut start
state right  look=shut start
state out    look=open goal
state pit    look=shut
left  tip_left  -> out
left  tip_right -> pit
right tip_right -> out
right tip_left  -> pit
window peephole left
"""

PIN = """
box Pin with a half way stop
# The same trap, but the knob first slides half way to either side. Half way towards the wrong side
# a spring rubs, and the knob can still go back. Letting the pin drop finishes the push.
state left        look=middle start
state right       look=middle start
state left_near   look=free
state left_far    look=rubs
state right_near  look=free
state right_far   look=rubs
state out         look=open goal
state pit         look=shut
left  half_left  -> left_near
left  half_right -> left_far
right half_right -> right_near
right half_left  -> right_far
left_near  back -> left
left_far   back -> left
right_near back -> right
right_far  back -> right
left_near  drop -> out
right_near drop -> out
left_far   drop -> pit
right_far  drop -> pit
"""

PIT = """
box Marble maze with a pit
# A marble rolls one cell at a time under a lid. The pit is on the upper way (u) or on the lower way
# (w). The maker put a wall behind the start only in the box with the upper pit.
state u_start look=shut start
state w_start look=shut start
state w_nook  look=shut
state u_up    look=shut
state u_down  look=shut
state w_up    look=shut
state w_down  look=shut
state pit     look=shut
state out     look=open goal
w_start west  -> w_nook
w_nook  east  -> w_start
u_start north -> u_up
u_up    south -> u_start
u_start south -> u_down
u_down  north -> u_start
w_start north -> w_up
w_up    south -> w_start
w_start south -> w_down
w_down  north -> w_start
u_up    east  -> pit
w_down  east  -> pit
u_down  east  -> out
w_up    east  -> out
"""

FLAP = """
box Drawer behind a flap
# A mark in the first room shows which of two drawers is safe. A flap lets the player into the
# second room and not back. Passing the flap is no trap, but without the mark it spoils the box.
state a_first  look=first start
state b_first  look=first start
state a_mark   look=star
state b_mark   look=moon
state a_second look=second
state b_second look=second
state out      look=open goal
state jam      look=stuck
a_first  lift -> a_mark
b_first  lift -> b_mark
a_mark   close -> a_first
b_mark   close -> b_first
a_first  flap -> a_second
b_first  flap -> b_second
a_second pull_left  -> out
a_second pull_right -> jam
b_second pull_right -> out
b_second pull_left  -> jam
"""


def tool_box(n=3):
    """Parts that come free in one hidden order. Finds are never lost. All parts can be tried at any
    time. The player sees which parts are free."""
    from itertools import permutations
    names = ["stick", "hook", "key", "ring", "cap", "peg"][:n]
    states, go, look, start, goal = [], {}, {}, [], []
    for order in permutations(names):
        for k in range(n + 1):
            s = "-".join(order) + f":{k}"
            states.append(s)
            look[s] = "+".join(sorted(order[:k])) or "none"
            if k < n:
                go[s, order[k]] = "-".join(order) + f":{k+1}"
        start.append("-".join(order) + ":0")
        goal.append(s)
    return Box("Stick, hook and key", states, names, go, look, start, goal)


EXAMPLES = {"coin": lambda: read_box(COIN), "pin": lambda: read_box(PIN),
            "pit": lambda: read_box(PIT), "flap": lambda: read_box(FLAP), "tools": tool_box}


def report(box, plan=False):
    say = ["", box.name, "=" * len(box.name)]
    yes = lambda x: "yes" if x else "no"
    say.append(f"states {len(box.states)}, pushes {len(box.pushes)}, starts {len(box.start)}")
    say.append(f"every push can be taken back: {yes(box.reversible())}")
    if not box.reversible():
        say.append(f"every push except traps and the win can be taken back: {yes(box.take_back())}")
    say.append(f"the goal can be seen: {yes(box.goal_seen())}")
    traps = box.traps()
    say.append(f"traps: {', '.join(f'{m} at {s}' for s, m in traps) or 'none'}")
    far = [box.distance(s) for s in box.start]
    say.append(f"fewest pushes in the open: {'impossible' if None in far else max(far)}")
    felt, hush, word = Solution(box), Solution(box, feel=False), fixed_list(box)
    say.append(f"fewest pushes when blocks are felt: {felt.pushes() if felt.fair() else 'no plan'}")
    say.append(f"fewest pushes when blocks are silent: {hush.pushes() if hush.fair() else 'no plan'}")
    say.append("one fixed list: " + ("none" if word is None else f"{len(word)}: {' '.join(word)}"))
    say.append(f"FAIR when blocks are felt: {yes(felt.fair())}")
    if felt.fair():
        if plan:
            for k in felt.first:
                say += felt.plan(k, "  ")
    else:
        k = smallest_caught(box)
        family = Solution(box, True, [k]).caught()
        assert check_caught(box, family)
        say.append(f"  can't be told apart in time: {', '.join(sorted(k))}")
        for c in sorted(family, key=lambda c: (len(c), sorted(c))):
            bad = [f"{m} loses at {s}" for m in box.pushes for s in sorted(c)
                   if s in box.alive and box.step(m, s) not in box.alive]
            say.append(f"  caught in {{{', '.join(sorted(c))}}}: {'; '.join(bad) or 'nothing new'}")
        if box.windows:
            w = fewest_windows(box)
            say.append("fewest offered windows that make it fair: " +
                       ("none are enough" if w is None else f"{len(w)}: {' '.join(w)}"))
        c = fewest_colours(box)
        if c:
            say.append(f"fewest colours behind one window of any kind: {c[0]}")
    return "\n".join(say)


def main():
    parser = argparse.ArgumentParser(description="Test whether a trick box is fair.")
    parser.add_argument("file", nargs="?", help="a text file with one box")
    parser.add_argument("--example", choices=sorted(EXAMPLES))
    parser.add_argument("--plan", action="store_true", help="print the winning plan")
    args = parser.parse_args()
    if args.file:
        with open(args.file, encoding="utf-8") as f:
            boxes = [read_box(f.read())]
    else:
        boxes = [EXAMPLES[e]() for e in ([args.example] if args.example else EXAMPLES)]
    for box in boxes:
        print(report(box, args.plan))


if __name__ == "__main__":
    main()
