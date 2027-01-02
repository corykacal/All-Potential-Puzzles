"""research/gates/convex_words.md: the written deformation leaves the legal set (lines 81 and 105-113).

Detour removal keeps the two closed edges around a vertex, so the play may still stand at the
FAR end of an edge, where the handles are free in the whole outer room K. The note then slides
the rail off that end into the strip while the handles are still outside the opening. The
theorem is not refuted: first trim every piece to the rail span of its two marked positions
(chords at levels strictly inside the edge, as in the note's own leaf step). That is legal,
never costs more, and makes the later moves legal too."""


def legal(q, z, room, opening):
    low, high = opening if 1 < q < 2 else room
    return low <= z <= high


def travel(path):
    return sum(abs(r - q) + abs(y - z) for (q, z), (r, y) in zip(path, path[1:]))


def shrink(piece, hub, v):
    """Lines 107-113: rail offset from the shared vertex times 1-v, joined to the fixed ends."""
    return piece[:1] + [(hub + (1 - v) * (q - hub), z) for q, z in piece] + piece[-1:]


def run(title, piece, hub, room, opening):
    print(title, piece)
    for v in (0, .25, .5, .75, 1):
        path = shrink(piece, hub, v)
        bad = [p for p in path if not legal(*p, room, opening)]
        print(f"  v={v}: travel {travel(path)}", f"ILLEGAL (rail, handle) {bad[0]}" if bad else "legal")


if __name__ == "__main__":
    # K=[0,2], one opening {1}, unit prices, word (1). The marked visit is at rail 1.5. The play
    # then backs out to rail 1, moves the handle 1-2-1 in the room, crosses and finishes.
    piece = [(1.5, 1), (1, 1), (1, 2), (1, 1), (2, 1), (2, 0), (3, 0)]
    run("As written, marked visit to goal:", piece, 2, (0, 2), (1, 1))
    run("Trimmed first:", [(1.5, 1), (2, 1), (2, 0), (3, 0)], 2, (0, 2), (1, 1))

    # Line 81, second letter of word 1 2 1 with openings {1} and {2}, K=[0,3]. u is the signed
    # distance from rail 2, negative in opening {1}. The note interpolates u to max(0,u).
    for v in (.25, .5, .75):
        u, z = -1, 3                          # back at rail 1, handle moved to 3: a legal state
        q = 2 + (1 - v) * u + v * max(0, u)
        print(f"Line 81, v={v}: rail {q}, handle {z}, opening (1, 1):",
              "legal" if legal(q, z, (0, 3), (1, 1)) else "ILLEGAL")
