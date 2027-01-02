"""Sharp sizes and extremal rules for reduced words. See research/boards/flip_peak.md."""

if __package__:
    from .flip_colors import Machine, through
else:
    from flip_colors import Machine, through


def ball(k, h):
    """Number of distinct reduced words, including the empty word."""
    if type(k) is not int or k < 2 or type(h) is not int or h < 0:
        raise ValueError("Need at least two buttons and a nonnegative radius")
    if k == 2:
        return 2*h+1
    return 1+k*((k-1)**h-1)//(k-2)


def peak(k, h):
    """Largest possible minimum slot count with k colors."""
    return ball(k, h)-int(h in (1, 2) or (k, h) == (2, 3))


def _palette(colors, root):
    k = len(colors)
    ball(k, 0)
    if any(type(c) is not int or not 0 <= c < k for c in colors+(root,)):
        raise ValueError("Use color numbers from zero through k-1")
    return k


def first_layer(colors, root=0):
    """Specify singleton colors, then report the final letter."""
    colors = tuple(colors)
    k = _palette(colors, root)
    return Machine(tuple(range(k))+(root,),
                   {a: (a,)*k+(c,) for a, c in enumerate(colors)}, k)


def full_three(colors, root=0):
    """Full radius-three test after normalizing both outer layers."""
    colors = tuple(colors)
    _palette(colors, root)
    changed = [c for i, c in enumerate(colors) if i != c]
    return colors[root] == root and bool(changed) and changed != [root]


def persistent(k):
    """One finite rule per k attaining the full ball at every large radius."""
    ball(k, 0)
    if k == 2:
        # On reduced words only 10 deviates from the final-letter output.
        return Machine((0, 1, 1, 0), {0: (0, 0, 1, 0), 1: (1, 1, 1, 2)}, 3)
    return first_layer(1 if a == 2 else a for a in range(k))


def hardest(k, h):
    """Return a deterministic rule read only on reduced words through h."""
    peak(k, h)
    if h == 1:
        return first_layer(range(k))
    if k == 2 and h in (2, 3):
        # Both endpoints of the line get 1, everything else gets 0.
        return Machine((0,)*h+(1,), {a: tuple(range(1, h+1))+(h,) for a in (0, 1)})
    return persistent(k)


def line_full(colors):
    """Test if a colored odd-length line forces one slot at every vertex."""
    w = tuple(colors)
    if len(w) % 2 == 0:
        raise ValueError("A ball on a line needs odd length")
    for i in range(1, len(w)):
        if i % 2:
            if w[:i] == w[-i:]:
                return False
        elif w[:i] == w[:i][::-1] or w[-i:] == w[-i:][::-1]:
            return False
    return True


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('buttons', type=int)
    parser.add_argument('radius', type=int)
    parser.add_argument('--build', action='store_true',
                        help='compile the entire ball and print all nontrivial pairs')
    args = parser.parse_args()
    k, h = args.buttons, args.radius
    print(peak(k, h), 'slots for', ball(k, h), 'reduced words')
    if args.build:
        device = through(hardest(k, h), h)
        print('colors', device.colors, 'start', device.start)
        for a, row in device.rows.items():
            print(a, [(i, j) for i, j in enumerate(row) if i < j])
