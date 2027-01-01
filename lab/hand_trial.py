"""Night Line. Move only the last signal right, keeping a single track.

python -B lab/hand_trial.py
python -B lab/hand_trial.py --size 6 --keys 2 --search
python -B lab/hand_trial.py --size 10 --summary

State strings run left to right. Signed clicks use one-based indices.
"""
import argparse
from collections import deque

if __package__:
    from .weave_puzzle import loops
else:
    from weave_puzzle import loops


def limits(n, keys):
    if n < 1 or keys < 1:
        raise ValueError("use at least one signal and one key")


def diagram(n):
    """Cyclic order of visits, with one bit per site. A_i, P_i, Q_i are consecutive."""
    limits(n, 1)
    word, red = [1, 1], 1
    for i in range(n):
        a, p, q = 3*i+1, 3*i+2, 3*i+3
        word.extend((a+3, q, a+3, p) if i+1 < n else (q, p))
        red |= 1 << (p-1)
    for last in (3*n, 3*n-1):
        word.extend(range(last, 0, -3))
    return tuple(word), red


def setting(state):
    if not state or any(c not in "LCR" for c in state):
        raise ValueError("use a nonempty LCR state")
    return sum({"L": 0, "C": 1, "R": 6}[c] << (3*i) for i, c in enumerate(state))


def trace(state):
    """Count circuits by following joined ends. Independent of the run test."""
    return loops(*diagram(len(state)), setting(state))


def single(state):
    """Linear scan of the marked R runs."""
    if not state:
        return False
    initial, odd = True, False
    for i, c in enumerate(state):
        if c == "R":
            if state[i+1:i+2] == "C":
                odd = not odd
            else:
                if odd and not initial:
                    return False
                initial = odd = False
        elif c == "C":
            if i and state[i-1] != "R":
                return False
        elif c != "L":
            return False
    return initial or not odd


def step(state, click):
    i = abs(click)-1
    if not 0 <= i < len(state):
        raise ValueError("unknown signal")
    pos = "LCR".index(state[i]) + (1 if click > 0 else -1)
    if not 0 <= pos < 3:
        raise ValueError("past an end stop")
    return state[:i] + "LCR"[pos] + state[i+1:]


def replay(n, keys, moves):
    """Verify all accepted clicks via direct tracing, returning every state."""
    limits(n, keys)
    states = ["L"*n]
    for click in moves:
        new = step(states[-1], click)
        if new.count("C") > keys or trace(new) != 1:
            raise ValueError(f"illegal move {click:+d} from {states[-1]}")
        states.append(new)
    if states[-1] != "L"*(n-1)+"R":
        raise ValueError("missed the target")
    return states


def counts(n, keys):
    """Simultaneous minima for every signal for the two solved regimes."""
    limits(n, keys)
    if keys == 1:
        return tuple(1 << i for i in range(n, 0, -1))
    if keys >= (n+1)//2:
        return tuple(2*i for i in range(n, 0, -1))
    raise ValueError("intermediate key counts require search")


def stage(i):
    """Extend a block of i-1 right signals to i, then release all keys."""
    park = tuple(range(1 if i % 2 else 2, i-1, 2))
    return tuple(-j for j in park) + (i, i) + park[::-1]


def construct(n, keys):
    limits(n, keys)
    if keys == 1:
        answer = []
        for t in range(1, 1 << n):
            i = (t & -t).bit_length()
            click = -i if (t >> i) & 1 else i
            answer.extend((click, click))
        return tuple(answer)
    if keys < (n+1)//2:
        raise ValueError("intermediate key counts require search")
    prefix = tuple(c for i in range(1, n) for c in stage(i))
    return prefix + stage(n) + tuple(-c for c in reversed(prefix))


def search(n, keys):
    """Breadth-first search on actual wiring, for small sizes only."""
    limits(n, keys)
    home, goal = "L"*n, "L"*(n-1)+"R"
    queue, parent, rejected = deque([home]), {home: None}, set()
    word, red = diagram(n)
    while queue:
        v = queue.popleft()
        if v == goal:
            moves = []
            while parent[v] is not None:
                v, click = parent[v]
                moves.append(click)
            return tuple(reversed(moves))
        for i, c in enumerate(v, 1):
            for click in ((i,) if c == "L" else (-i,) if c == "R" else (-i, i)):
                w = step(v, click)
                if w in parent or w in rejected:
                    continue
                if w.count("C") > keys or loops(word, red, setting(w)) != 1:
                    rejected.add(w)
                    continue
                parent[w] = (v, click)
                queue.append(w)
    raise AssertionError("one key always suffices")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, default=4)
    parser.add_argument("--keys", type=int, help="default is enough for minimum travel")
    parser.add_argument("--search", action="store_true", help="explicit shortest path")
    parser.add_argument("--summary", action="store_true", help="omit the script and wiring")
    args = parser.parse_args()
    n = args.size
    keys = (n+1)//2 if args.keys is None else args.keys
    if not 1 <= n <= 500 or keys <= 0:
        parser.error("use 1 to 500 signals and a positive number of keys")
    supply = f"{keys} key" + ("s" if keys != 1 else "")
    if args.search:
        if n > 12:
            parser.error("search limited to 12 signals")
        moves = search(n, keys)
    else:
        if 1 < keys < (n+1)//2:
            parser.error("use --search for intermediate key counts")
        if args.summary:
            print(f"{sum(counts(n, keys))} clicks with {supply}")
            return
        if (keys == 1 and n > 13) or n > 32:
            parser.error("use --summary for a long script")
        moves = construct(n, keys)
    states = replay(n, keys, moves)
    print(f"{len(moves)} clicks with {supply}")
    if not args.summary:
        labels = [f"{'APQ'[j%3]}{1+j//3}" for j in range(3*n)]
        print("Route", *(labels[j-1] for j in diagram(n)[0]))
        print("  ", states[0])
        for click, state in zip(moves, states[1:]):
            print(f"{click:+3d}", state)


if __name__ == "__main__":
    main()
