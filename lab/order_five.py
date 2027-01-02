"""Two oriented nine-sided disks presenting a loop of order five.

See research/spaces/order_five.md. Local vertices 0..8 follow the boundary of
each disk. Labels identify their images in the nine-stage complex.
"""

P = (0, 1, 2)
Q = (0, 3, 4)
DISKS = (
    (P + Q + Q + (5,),
     ((3, 4, 2), (0, 1, 8), (6, 7, 9), (6, 9, 5), (1, 7, 8),
      (1, 9, 7), (2, 4, 5), (2, 5, 9), (1, 2, 9))),
    (P + P + (0, 4, 3) + (6, 7, 8),
     ((0, 1, 9), (1, 2, 9), (3, 10, 2), (2, 10, 9), (3, 4, 10),
      (4, 11, 10), (4, 5, 11), (6, 11, 5), (0, 9, 8), (8, 9, 7),
      (7, 9, 10), (7, 10, 11), (6, 7, 11))),
)


def triangles():
    """Return each disk's image as a tuple of oriented triangles."""
    return tuple(tuple(tuple(labels[i] for i in face) for face in faces)
                 for labels, faces in DISKS)


if __name__ == "__main__":
    for patch in triangles():
        print(" ".join("".join(map(str, face)) for face in patch))
