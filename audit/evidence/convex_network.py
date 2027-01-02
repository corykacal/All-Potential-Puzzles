"""research/gates/convex_words.md, "A network of sliding passages" (lines 127-129): the reused
deformation leaves the legal set, already without any backtracking.

Graph S - A - G with handle region [0,2] at each vertex and {1} on both open edges, start and
goal setting 1. The play lifts the handle to 2 and back at the start tip, then goes straight
to G. The final reduction multiplies the signed distance from A by 1-v, so the start tip moves
into the open edge while the handle is at 2. The classification itself is not refuted: replace
the handles by chords between the fixed tip setting and crossings of levels inside the edge
(or, at an interior visit, trim to the marked position) before moving the rail."""


def legal(u, z):
    return 0 <= z <= 2 if u in (-1, 0, 1) else z == 1


if __name__ == "__main__":
    play = [(-1, 1), (-1, 2), (-1, 1), (0, 1), (1, 1)]
    assert all(legal(*p) for p in play)
    for name, path in [("as written", play), ("chords first", [(u, 1) for u, _ in play])]:
        for v in (0, .5, 1):
            moved = [((1 - v) * u, z) for u, z in path]
            bad = [p for p in moved if not legal(*p)]
            print(f"{name}, v={v}:", f"ILLEGAL (distance from A, handle) {bad[0]}" if bad else "legal")
