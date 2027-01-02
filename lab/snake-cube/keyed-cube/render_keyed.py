"""Product pictures of a Keyed Cube board, from the export meshes.

This script needs an older lighting kit and no longer runs. It is kept as a record.

python render_keyed.py [--shot hero|tip|solved|steps|all]
    [--board ID] [--backdrop white|retro] [--samples 14]

boards.json gives the board and its solution, keyed-mesh.js the two solids. The
cube is posed by rolling the mesh itself about the cell borders, and the hole
that lands is checked against the peg at every stop. Paint is for the picture:
pegs and pockets get their own lacquer, the printed parts are one colour each.
"""
import argparse
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import render_common_sk as R
from mathutils import Matrix, Vector  # bundled with bpy, so after it

EXPORT = r"""
const fs=require("fs"),vm=require("vm"),[,root,text]=process.argv;
for (const f of ["docs/core.js","docs/geometry.js","lab/snake-cube/keyed-cube/shapes.js","lab/snake-cube/keyed-cube/keyed-mesh.js"])
  vm.runInThisContext("globalThis.window=globalThis;"+fs.readFileSync(root+"/"+f,"utf8"),{filename:f});
const G=PuzzleGeometry, k=KeyedMesh.kit(JSON.parse(text));
console.log(JSON.stringify({params:k.params,floor:k.floor,parts:k.parts.map(p=>{
  const b=G.bounds(p.v), c=b.lo.map((x,j)=>(x+b.hi[j])/2);
  return {v:p.v.map(q=>q.map((x,j)=>x-c[j])),f:p.f,center:p.center};
})}));
"""
STEP = {"N": (0, 1), "S": (0, -1), "E": (1, 0), "W": (-1, 0)}


def cell(board, x, y):
    return board["cells"][board["rows"] - 1 - y][x]


def states(board):
    """Cell and the hole facing each way at every stop of the solution."""
    face, x, y = dict(board["cube"]), board["start"]["x"], board["start"]["y"]
    cycle = {"N": ("top", "north", "bottom", "south"), "S": ("top", "south", "bottom", "north"),
             "E": ("top", "east", "bottom", "west"), "W": ("top", "west", "bottom", "east")}
    out = [(x, y, face)]
    for d in board["solution"]:
        c, old = cycle[d], face
        face = dict(old)
        for a, b in zip(c, c[1:] + c[:1]):
            face[b] = old[a]
        x, y = x + STEP[d][0], y + STEP[d][1]
        peg = cell(board, x, y)
        if peg != "." and peg != face["bottom"]:
            raise SystemExit(f"Roll {len(out)}: hole {face['bottom']} landed on peg {peg}")
        out.append((x, y, face))
    if cell(board, x, y) != "S":
        raise SystemExit("The solution does not end on the star")
    return out


def roll(pose, d, side, floor, degrees=90):
    """Tip the cube about the border line it rolls over. Millimetres."""
    dx, dy = STEP[d]
    c = pose.translation
    pivot = Vector((c.x + dx * side / 2, c.y + dy * side / 2, floor))
    spin = Matrix.Rotation(math.radians(degrees), 4, Vector((-dy, dx, 0)))
    return Matrix.Translation(pivot) @ spin @ Matrix.Translation(-pivot) @ pose


class Look:
    def __init__(self, board, data):
        self.board, self.data = board, data
        self.side, self.floor = data["params"]["side"], data["floor"]
        b, c = data["parts"]
        self.meshes = [R.mesh("board", b["v"], b["f"], .25), R.mesh("cube", c["v"], c["f"], .3)]
        self.paint_board(self.meshes[0], b["center"])
        self.paint_cube(self.meshes[1])
        start = Matrix.Translation(Vector(c["center"]))
        self.poses = [start]
        for d in board["solution"]:
            self.poses.append(roll(self.poses[-1], d, self.side, self.floor))

    def paint_board(self, m, center):
        for n in ("blue", "aqua", "yellow"):
            m.materials.append(R.lacquer(n))
        p, s = self.data["params"], self.side
        cols, rows = self.board["cols"], self.board["rows"]
        inner = s / 2 - p["rail"] - .3
        for q in m.polygons:
            c = q.center * R.UNIT + Vector(center)
            u, v = c.x / s + cols / 2, c.y / s + rows / 2
            x, y = math.floor(u), math.floor(v)
            if max(abs(u - x - .5), abs(v - y - .5)) * s < inner and c.z > self.floor + .05:
                q.material_index = 2 if cell(self.board, x, y) == "S" else 1

    def paint_cube(self, m):
        for n in ("yellow", "navy"):
            m.materials.append(R.lacquer(n))
        p = self.data["params"]
        h, reach = self.side / 2, self.side / 2 - p["rail"] - p["slack"] - .1
        for q in m.polygons:
            c = sorted(abs(t) * R.UNIT for t in q.center)
            # Below the face plane and clear of the edge coves: a pocket.
            if c[1] < reach and h - p["depth"] - .1 < c[2] < h - p["mouth"] - .05:
                q.material_index = 1

    def draw(self, pose, trail=0):
        ids = [[list(r) for r in Matrix.Translation(Vector(self.data["parts"][0]["center"]))],
               [list(r) for r in pose]]
        objs = [R.place(m, M, None, m.name) for m, M in zip(self.meshes, ids)]
        z = self.floor + self.data["params"]["peg"] + 1.6
        for a, b in zip(self.poses[:trail], self.poses[1:trail + 1]):
            R.rod((*a.translation.xy, z), (*b.translation.xy, z), 1.5, R.lacquer("red"))
            R.ball((*a.translation.xy, z), 1.5 if a is not self.poses[0] else 3, R.lacquer("red"))
        return objs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--shot", default="all")
    ap.add_argument("--board", default="", help="id in boards.json, else the first board")
    ap.add_argument("--backdrop", default="white", choices=["white", "retro"])
    ap.add_argument("--samples", type=int, default=14)
    ap.add_argument("--width", type=int, default=1400)
    o = ap.parse_args()
    board = next((b for b in json.load(open(os.path.join(HERE, "boards.json")))["boards"] if o.board in ("", b["id"])), None)
    if not board:
        raise SystemExit("No board " + o.board)
    path = states(board)
    print(board["id"], board["solution"], "every landing matches its peg")
    data = R.run_node(EXPORT, os.path.dirname(os.path.dirname(os.path.dirname(HERE))), json.dumps(board))
    word, tag = board["solution"], "-retro" if o.backdrop == "retro" else ""
    shots = ["hero", "tip", "solved", "steps"] if o.shot == "all" else [o.shot]

    def picture(name, width, height, pose, az, el, trail=0, near=None):
        R.reset(width, height, o.samples)
        look = Look(board, data)
        objs = look.draw(pose(look), trail)
        R.bpy.context.view_layer.update()
        R.studio(objs, 0, o.backdrop, az, sun=.8)
        frame = objs if near is None else [objs[1], R.marker(near(look), look.side * .62)]
        if o.backdrop == "white":
            R.camera(frame, az, el, margin=1.08)
        else:
            R.camera(frame, az, 30, 24, 1.3, .13)
        R.shoot(name, o.backdrop)
        return name

    w = o.width
    for shot in shots:
        out = f"{R.OUT}/keyed-{shot}{tag}.png"
        if shot == "hero":
            picture(out, w, round(w * .75), lambda k: k.poses[0], -62, 42)
        elif shot == "solved":
            picture(out, w, round(w * .75), lambda k: k.poses[-1], -62, 42)
        elif shot == "tip":
            # Look back along the last roll, so the star hole is seen coming down.
            dx, dy = STEP[word[-1]]
            az = math.degrees(math.atan2(dy, dx)) - 32
            picture(out, w, round(w * .75), lambda k: roll(k.poses[-2], word[-1], k.side, k.floor, 27), az, 24,
                    near=lambda k: k.poses[-1].translation)
        else:
            n = min(8, len(word) + 1)
            keep = [round(i * len(word) / (n - 1)) for i in range(n)]
            files = [picture(f"{R.SCRATCH}/keyed-step-{i}.png", 480, 400, lambda k: k.poses[i], -62, 48, i) for i in keep]
            R.strip(files, out, w, columns=4, labels=["Start" if i == 0 else f"Roll {i}" for i in keep])


if __name__ == "__main__":
    main()
