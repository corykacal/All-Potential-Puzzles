"""Sharp worst-case slot counts for one color per button. See research/boards/slot_peak.md."""
from collections import Counter

if __package__:
    from .delay_colors import Machine
else:
    from delay_colors import Machine


def peak(k, h):
    """Largest minimum number of reversible slots over all depth h truth tables."""
    if type(k) is not int or k < 2 or type(h) is not int or h < 0:
        raise ValueError("At least two letters and a nonnegative horizon required")
    total = (k**(h+1)-1)//(k-1)
    return total - (h if h < 3 or (k, h) == (2, 3) else h+1)


def tree(k, h, changes=None, root=0):
    """Full table by breadth-first index. A change overrides the last-letter color."""
    peak(k, h)
    if type(root) is not int or not 0 <= root < k:
        raise ValueError('Invalid root color')
    last = (k**h-1)//(k-1)
    colors = [root] + list(range(k))*last
    for i, c in (changes or {}).items():
        if not 0 < i < len(colors) or c not in range(k):
            raise ValueError("Bad nonroot index or color")
        colors[i] = c
    rows = {a: tuple(k*i+1+a if i < last else i for i in range(len(colors)))
            for a in range(k)}
    return Machine(tuple(colors), rows)


def hardest(k, h):
    """Explicit maximizing truth table. Use peak alone for large h."""
    peak(k, h)
    if h == 2:
        # Change the output on 00 only.
        changes = {k+1: 1}
    elif (k, h) == (2, 3):
        # Change the output on 000 and 100.
        changes = {7: 1, 11: 1}
    else:
        changes = {(k**i-1)//(k-1): 1 for i in range(1, h+1)}
    return tree(k, h, changes)


def marked_ok(k, letters, colors):
    """Peak criterion from just the path. colors includes the root.

    Necessary and sufficient for h>=5, also for h=4 and k>=3 or h=3 and k>=4.
    """
    h = len(letters)
    peak(k, h)
    if (len(colors) != h+1 or any(type(a) is not int or not 0 <= a < k
                                  for row in (letters, colors) for a in row)
            or any(a == b for a, b in zip(letters, colors[1:]))):
        raise ValueError("Need a root and one changed color at every positive prefix")
    incoming = [-1, *letters]
    # Longest common prefixes of the sequences of (letter, changed color)
    # starting at i and j, using only the previous row.
    suffixes = [0]*(h+1)
    for j in reversed(range(1, h)):
        for i in range(j):
            if letters[i] == letters[j] and colors[i+1] == colors[j+1]:
                suffixes[i] = 1 + suffixes[i+1]
            else:
                suffixes[i] = 0
            if (suffixes[i] == h-j and colors[i] == colors[j]
                    and incoming[i] != incoming[j]):
                return False
    return True


def border_ok(bits, root):
    """Is every nonempty proper border preceded in the word by the root bit?"""
    if root not in (0, 1) or any(b not in (0, 1) for b in bits):
        raise ValueError("Expected bits")
    return all(bits[j-1] == root or bits[j:] != bits[:-j] for j in range(1, len(bits)))


def exceptional(bits, root=0):
    """Flip outputs just on the positive prefixes of the given bit string."""
    if any(b not in (0, 1) for b in bits):
        raise ValueError("Expected bits")
    changes = {}
    q = 0
    for bit in bits:
        q = 2*q+1+bit
        changes[q] = 1-bit
    return tree(2, len(bits), changes, root)


def decoder(machine, h):
    """Return one optimal reverse policy for machines with nonnegative integer buttons.

    Each result entry is a tuple indexed by state, giving a letter to
    delete, -1 for a blank or None on an unvisited signature.
    """
    if any(type(a) is not int or a < 0 for a in machine.rows):
        raise ValueError("Expected nonnegative button indices")
    actions = [(-1, range(len(machine.colors))), *machine.rows.items()]
    layers = machine._layers(h)
    counts, _ = next(layers)
    policy = []
    for needs, coarse in layers:
        best = {}
        for a, row in actions:
            incoming = Counter()
            for p, weight in counts.items():
                incoming[coarse[row[p]]] += weight
            for q, value in incoming.items():
                if value == needs[q]:
                    best[q] = a
        policy.append(tuple(best.get(q) for q in coarse))
        counts = needs
    return tuple(reversed(policy))


def survives(machine, policy, word):
    """Test if this word has a surviving padding under a reverse policy."""
    path = [machine.start]
    for a in word:
        path.append(machine.rows[a][path[-1]])
    for t, decisions in enumerate(policy):
        if len(path)-1 > len(policy)-t:
            return False
        a = decisions[path[-1]]
        if a == -1:
            continue
        if len(path) == 1 or word[len(path)-2] != a:
            return False
        path.pop()
    return len(path) == 1
