"""Pictures of Shape Snake from its export meshes and its verified fold.

    python render_snake.py [hero shapes fold card]     all four when none is named

snake-mesh.js gives the cubes, the tray and the solids. snake-motion.js gives
the route, and a picture is never made from a route that fails its own check.
"""
import itertools
import json
import math
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import render_common_sk as R  # noqa: E402

HEART = "heart-12"              # the heart with the shortest known route
WINDING = ("heart-5", 37)       # a heart, and the move before which its chain lies most open
FRONT, BACK = "red", "blue"     # the front of the picture and the rest, as in the website kit
SOLIDS = [  # id, toy colour, turn on the table, place on the table in cubes
    ("umbrella-1", "purple", 12, (-12.2, 6)), ("chair-1", "blue", 24, (-4.4, 6)),
    ("giraffe-1", "yellow", 16, (3.4, 6)), ("boat-1", "sky", 14, (11.6, 6)),
    ("dinosaur-1", "green", 18, (-12.6, -5.5)), ("dog-1", "orange", 18, (-3.4, -5.5)),
    ("duck-1", "teal", 20, (4.8, -5.5)), ("heart-12", "red", 0, (13.4, -5.5)),
]

EXPORT = r"""
const fs=require("fs"),vm=require("vm"),[,text,withRoute]=process.argv, entry=JSON.parse(text);
globalThis.window=globalThis;
for (const f of ["docs/core.js","docs/geometry.js","lab/snake-cube/shape-snake/snake-mesh.js","lab/snake-cube/shape-snake/snake-motion.js"])
  vm.runInThisContext(fs.readFileSync(f,"utf8"),{filename:f});
const G=PuzzleGeometry, P=SnakeMesh.defaults(1), M=SnakeMesh.measure(P), parts=SnakeMesh.kit(entry,P);
const kinds=parts.map((p,i)=>i<36?p.name.split(" ")[0]:"Tray"), meshes={};
parts.forEach((p,i)=>{
  if (meshes[kinds[i]]) return;
  const b=G.bounds(p.v), c=b.lo.map((x,j)=>(x+b.hi[j])/2);
  meshes[kinds[i]]={v:p.v.map(q=>q.map((x,j)=>x-c[j])),f:p.f};
});
const rest=w=>SnakeMesh.pose(parts,entry,P,w).slice(0,36).map(p=>({R:p.turn,c:p.center}));
const tray=SnakeMesh.pose(parts,entry,P,"tray")[36];
const out={shift:tray?tray.center.slice(0,2):[0,0],pitch:M.pitch,cord:M.cord,rim:G.bounds(meshes.Tray?.v||[[0,0,0]]).size[2],kinds,meshes,
  brick:rest("brick"),target:rest("target"),tray:rest("tray")};
if (+withRoute) {
  const moves=SnakeMotion.plan(entry);
  if (!SnakeMotion.verify(entry,moves).ok) throw Error("The route does not pass its own check");
  const ts=[0,.14,.28,.42,.5,.58,.72,.86];
  out.moves=moves.map(({type,phase,k})=>({type,phase,k}));
  out.route=moves.map((m,i)=>ts.map(t=>SnakeMotion.pose(entry,moves,i,t).map(p=>[...p.R,...p.t])));
  out.route.push([SnakeMotion.pose(entry,moves,moves.length,0).map(p=>[...p.R,...p.t])]);
}
console.log(JSON.stringify(out));
"""


def load(name, route=False):
    rows = json.load(open(HERE/"catalog.json"))
    entry = next(e for e in rows if e["id"] == name)
    data = R.run_node(EXPORT, json.dumps(entry), int(route))
    front = min(y for _, y, _ in entry["target"])
    data["coats"] = [FRONT if y == front else BACK for _, y, _ in entry["target"]]
    return data


def resting(rows):
    """Centres in mm and rotations of a finished solid."""
    return np.array([p["c"] for p in rows], float), np.array([p["R"] for p in rows], float)


def moment(data, step, k):
    """Centres in mm and rotations at one sampled moment of the route."""
    m = np.array(data["route"][step][k], float)
    home = np.array([p["R"] for p in data["brick"]], float)
    return m[:, 9:]*data["pitch"], m[:, :9].reshape(-1, 3, 3) @ home


def spun(degrees):
    a = math.radians(degrees)
    return np.array([[math.cos(a), -math.sin(a), 0], [math.sin(a), math.cos(a), 0], [0, 0, 1]])


def chain(stage, data, where, coats, turn=np.eye(3), at=(0, 0), tray=None):
    """Rest a pose of the chain on z = 0, its middle over `at` in mm."""
    points, frames = where
    points, frames = points @ turn.T, turn @ frames
    low = (points[:, 2] - np.abs(frames[:, 2]).sum(1)*data["pitch"]*.495).min()
    middle = (points.max(0) + points.min(0))/2
    move = np.array([at[0] - middle[0], at[1] - middle[1], (1.6 if tray else 0) - low])
    points = points + move
    parts = []
    for i, (p, f) in enumerate(zip(points, frames)):
        pose = np.eye(4)
        pose[:3, :3], pose[:3, 3] = f, p
        kind = data["kinds"][i]
        parts.append(stage.put(kind, data["meshes"][kind], coats[i % len(coats)], pose))
    for a, b in zip(points, points[1:]):
        if np.linalg.norm(b - a) > data["pitch"]*1.03:      # the cord shows where a joint is pulled open
            parts.append(stage.rod(a, b, data["cord"]/2))
    if tray:
        pose = np.eye(4)
        pose[:3, :3], pose[:3, 3] = turn, turn @ (*data["shift"], 0) + (*at, data["rim"]/2)
        parts.append(stage.put("Tray " + tray, data["meshes"]["Tray"], "tray", pose))
    return parts


def empty(stage, data, turn, at):
    """The goal tray with nothing in it."""
    pose = np.eye(4)
    pose[:3, :3], pose[:3, 3] = turn, (*at, data["rim"]/2)
    return stage.put("Tray empty", data["meshes"]["Tray"], "tray", pose)


def quarter_turns():
    for p in itertools.permutations(range(3)):
        for s in itertools.product((1, -1), repeat=3):
            M = np.zeros((3, 3))
            M[range(3), p] = s
            if np.linalg.det(M) > 0:
                yield M


def loose(data, step, tilt):
    """The chain as it is just before a move, the way up that stands on a table and shows most cubes."""
    eye, best = np.array([0, -math.cos(math.radians(tilt)), math.sin(math.radians(tilt))]), (-1e9,)
    points, flat = moment(data, step, 0)[0]/data["pitch"], np.eye(3) - np.outer(eye, eye)
    for way in quarter_turns():
        p = points @ way.T
        foot, com = p[p[:, 2] < p[:, 2].min() + .1][:, :2], p[:, :2].mean(0)
        if len(foot) < 6 or (foot.min(0) - .2 > com).any() or (foot.max(0) + .2 < com).any():
            continue
        deep, on = p @ eye, p @ flat
        cover = np.linalg.norm(on[:, None] - on[None], axis=2) < .75
        seen = sum(not (cover[k] & (deep > deep[k] + .3)).any() for k in range(len(p)))
        score = seen - 2*max(0, np.ptp(p[:, 0]) - 10) - 3*max(0, np.ptp(p[:, 2]) - 3)
        if score > best[0]:
            best = (score, way)
    return best[1]


def hero():
    """Start, loose and solved on one table, under one camera."""
    data, tilt = load(WINDING[0], True), 46
    stage = R.Set(626, 220, 6.26, edge=.014, lens=4)
    half, way, size = moment(data, WINDING[1], 0), loose(data, WINDING[1], tilt), data["pitch"]
    wide = (np.ptp(half[0] @ way.T, axis=0)[0] + size)/2
    coats = data["coats"]
    parts = chain(stage, data, resting(data["brick"]), coats, spun(28), (-wide - 4.3*size, 1.6*size))
    parts.append(empty(stage, data, spun(-10), (-wide - 3.9*size, -4.6*size)))
    parts += chain(stage, data, half, coats, way)
    parts += chain(stage, data, resting(data["tray"]), coats, spun(-10), (wide + 4.7*size, 0), "heart")
    R.place(parts, (tilt, 0, 0), 5.9, 1.95)
    stage.frame(R.PICTURES/"shape-snake.png", "Snake", "One chain of 36 cubes. Unfold the brick, then fill the heart.")


def shapes():
    """Eight solids that chains from the catalog fold into."""
    stage, parts = R.Set(626, 330, 6.26, edge=.014, lens=4), []
    for name, coat, turn, (x, y) in SOLIDS:
        data = load(name)
        flat = name.startswith("heart")
        pose = resting(data["tray" if flat else "target"])
        at = x*data["pitch"], y*data["pitch"]
        one = chain(stage, data, pose, [coat], spun(turn), at, name if flat else None)
        if flat:        # lean the tray back, so that the heart faces the viewer
            hinge = R.Matrix.Translation((at[0], at[1] - 2.5*data["pitch"], 0))
            for part in one:
                part.matrix_world = hinge @ R.Matrix.Rotation(math.radians(38), 4, "X") @ hinge.inverted() @ part.matrix_world
        parts += one
    R.place(parts, (30, 0, 0), 5.9, 3.0)
    stage.frame(R.PICTURES/"snake-shapes.png", "Snake", "Easy to hard. One solution each, but two for the umbrella and the boat.")


def card():
    """The heart in its goal tray, for the site icon and the readme card."""
    data, stage = load(HEART), R.card_set()
    parts = chain(stage, data, resting(data["tray"]), data["coats"], tray="heart")
    R.place(parts, (60, 0, -14), 2.06, 1.42, (0, .01))
    R.save_card(stage, "snake", "Snake", "Fold a brick into a heart")


def fold():
    """The brick becomes a heart. Every frame is a moment of the verified route."""
    data = load(HEART, True)
    w, h, sharp = 226, 190, 2
    stage, pitch = R.Set(w, h, 2.5, samples=5, sharp=sharp, lens=2.2), data["pitch"]
    stops = []                  # move, sampled moment
    for i, move in enumerate(data["moves"]):
        stops += [(i, k) for k in ((0, 2, 3, 5, 6) if abs(move.get("k", 2)) == 2 else (0, 2, 4, 6))]
    stops.append((len(data["moves"]), 0))
    poses = [moment(data, *stop) for stop in stops]
    # The chain opens to seven times the brick's width. Follow its middle and ease the zoom.
    def eased(rows, reach):
        bell = np.exp(-.5*(np.arange(-3*reach, 3*reach + 1)/reach)**2)
        return np.stack([np.convolve(np.pad(r, 3*reach, "edge"), bell/bell.sum(), "valid") for r in rows.T], 1)
    turn = np.array(R.turned(18, 0, -24))
    middle = eased(np.array([(p.max(0) + p.min(0))/2 for p, _ in poses]), 4)
    reach = np.array([np.abs((p - m) @ turn[:3, :3].T).max(0) + .9*pitch for (p, _), m in zip(poses, middle)])
    need = np.maximum(reach[:, 0]/1.1, reach[:, 2]/.84)
    need = np.array([need[max(0, k-4):k+5].max() for k in range(len(need))])
    zoom = np.exp(-eased(np.log(need)[:, None], 4))[:, 0]
    cubes = [stage.put(k, data["meshes"][k], data["coats"][i]) for i, k in enumerate(data["kinds"][:36])]
    back, before, pictures, delays = R.table(w, h), None, [], []
    for (i, _), (points, frames), m, near in zip(stops, poses, middle, zoom):
        points, cords, camera = points - m, [], np.diag((near, near, near, 1)) @ turn
        for cube, p, f in zip(cubes, points, frames):
            pose = np.eye(4)
            pose[:3, :3], pose[:3, 3] = f, p
            cube.matrix_world = R.Matrix(camera @ pose)
        for a, b in zip(points, points[1:]):
            if np.linalg.norm(b - a) > pitch*1.03:
                cords.append(stage.rod(a, b, data["cord"]/2))
                cords[-1].matrix_world = R.Matrix(camera) @ cords[-1].matrix_world
        flat = R.over(back, R.shrink(stage.film(), sharp))
        for cord in cords:
            R.bpy.data.objects.remove(cord)
        if before is not None:      # leave pixels alone unless they really changed
            still = np.abs(flat - before).max(-1) < 4
            flat[still] = before[still]
        before = flat
        move = data["moves"][i] if i < len(data["moves"]) else None
        caption = ("A heart from one chain" if not move else "Turn it upright" if move["type"] == "turn"
                   else "Unfold the brick" if move["phase"] == "open" else "Fold the heart")
        pictures.append(R.grow(R.window(R.dither(flat), "Snake", caption)))
        delays.append(7)
    delays[0], delays[-1] = 130, 260
    R.save_gif(R.PICTURES/"snake-fold.gif", pictures, delays)
    print("WROTE snake-fold.gif,", len(pictures), "frames", flush=True)


JOBS = {"hero": hero, "shapes": shapes, "card": card, "fold": fold}

if __name__ == "__main__":
    for job in sys.argv[1:] or JOBS:
        JOBS[job]()
