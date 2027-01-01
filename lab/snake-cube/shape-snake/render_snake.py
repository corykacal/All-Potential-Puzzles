"""Product pictures of a Shape Snake, from the export meshes and a real route.

python render_snake.py [--shot brick|half|solved|hero|all]
    [--id heart-1] [--backdrop white|retro] [--colours red,pink] [--samples 14]

snake-mesh.js gives the cubes and both solids. snake-motion.js gives the route
and the mid-fold pose is a moment of one of its swivels, set on the table the
way it would rest. Both are read through node and cached in RENDER_OUT/scratch.
"""
import argparse
import itertools
import json
import math
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import render_common_sk as R

EXPORT = r"""
const fs=require("fs"),vm=require("vm"),[,root,text]=process.argv, entry=JSON.parse(text);
for (const f of ["docs/core.js","docs/geometry.js","lab/snake-cube/shape-snake/snake-mesh.js","lab/snake-cube/shape-snake/snake-motion.js"])
  vm.runInThisContext("globalThis.window=globalThis;"+fs.readFileSync(root+"/"+f,"utf8"),{filename:f});
const G=globalThis.PuzzleGeometry, P=SnakeMesh.defaults(1), M=SnakeMesh.measure(P), parts=SnakeMesh.kit(entry,P);
const kinds=parts.map((p,i)=>i<36?p.name.split(" ")[0]:"Tray"), meshes={};
parts.forEach((p,i)=>{
  if (meshes[kinds[i]]) return;
  const b=G.bounds(p.v), c=b.lo.map((x,j)=>(x+b.hi[j])/2);
  meshes[kinds[i]]={v:p.v.map(q=>q.map((x,j)=>x-c[j])),f:p.f};
});
const rest=w=>SnakeMesh.pose(parts,entry,P,w).slice(0,36).map(p=>({R:p.turn,c:p.center.map(x=>x/M.pitch)}));
const moves=SnakeMotion.plan(entry);
console.log(JSON.stringify({pitch:M.pitch,cord:M.cord,kinds:kinds.slice(0,36),meshes,
  brick:rest("brick"),solved:rest("target"),moves,verified:SnakeMotion.verify(entry,moves).ok,
  route:moves.map((m,i)=>[.4,.5,.999].map(t=>SnakeMotion.pose(entry,moves,i,t).map(p=>[...p.R,...p.t])))}));
"""


def load(wanted):
    rows = json.load(open(os.path.join(HERE, "catalog.json")))
    entry = next((e for e in rows if wanted in (e["id"], e.get("name"))), None)
    if not entry:
        raise SystemExit("No catalog entry " + wanted)
    newest = max(os.path.getmtime(os.path.join(HERE, f)) for f in ("catalog.json", "snake-mesh.js", "snake-motion.js"))
    cache = os.path.join(R.SCRATCH, entry["id"] + ".json")
    if not os.path.exists(cache) or os.path.getmtime(cache) < newest:
        os.makedirs(R.SCRATCH, exist_ok=True)
        data = R.run_node(EXPORT, os.path.dirname(os.path.dirname(os.path.dirname(HERE))), json.dumps(entry))
        json.dump(data, open(cache, "w"))
    data = json.load(open(cache))
    print(entry["id"], len(data["moves"]), "moves, verified", data["verified"])
    return data


def resting(rows):
    return np.array([p["c"] for p in rows], float), [np.array(p["R"], float) for p in rows]


def quarter_turns():
    for p in itertools.permutations(range(3)):
        for s in itertools.product((1, -1), repeat=3):
            M = np.zeros((3, 3))
            for i in range(3):
                M[i, p[i]] = s[i]
            if np.linalg.det(M) > 0:
                yield M


def half_open(data, step=None, az=-80, el=28):
    """The route moment, and the way up, that reads best as a loose chain."""
    home = [np.array(p["R"], float) for p in data["brick"]]
    a, e = math.radians(az), math.radians(el)
    eye = np.array([math.cos(a) * math.cos(e), math.sin(a) * math.cos(e), math.sin(e)])
    flat = np.eye(3) - np.outer(eye, eye)
    turns, best = list(quarter_turns()), {}
    for i, (move, times) in enumerate(zip(data["moves"], data["route"])):
        if move["type"] != "swivel" or abs(move["k"]) != 1 or step not in (None, i + 1):
            continue
        m = np.array(times[1], float)
        rot, pos = m[:, :9].reshape(-1, 3, 3), m[:, 9:]
        near = np.linalg.norm(pos[:, None] - pos[None], axis=2)
        packed = sum((near < 1.05).sum(1) >= 5)
        for Q in turns:
            p = pos @ Q.T
            # Lowest corner of each cube, then the footprint it stands on.
            low = p[:, 2] - np.abs(np.einsum("ij,njk->nik", Q, rot)[:, 2]).sum(1) / 2
            foot, com = p[low < low.min() + .03][:, :2], p[:, :2].mean(0)
            if len(foot) < 4 or (foot.min(0) - .4 > com).any() or (foot.max(0) + .4 < com).any():
                continue
            # A cube counts as seen when no nearer cube covers its centre.
            deep, on = p @ eye, p @ flat
            cover = np.linalg.norm(on[:, None] - on[None], axis=2) < .75
            seen = sum(not (cover[k] & (deep > deep[k] + .3)).any() for k in range(len(p)))
            span = np.ptp(p, axis=0)
            if step is None and (seen < 20 or packed < 2):
                continue  # still a solid, or nothing of a solid left
            score = (seen + .5 * min(packed, 14) - .8 * abs(span[0] - 8)
                     - 3 * max(0, span[2] - 4) - max(0, span[1] - 5))
            if i not in best or score > best[i][0]:
                best[i] = (score, p, [Q @ r @ h for r, h in zip(rot, home)], i + 1, int(seen), int(packed))
    if not best:
        raise SystemExit("No route moment rests on the table")
    rank = sorted(best.values(), key=lambda b: -b[0])
    for b in rank[:9]:
        print("step %d of %d: score %.1f, %d cubes seen, %d packed" % (b[3], len(data["moves"]), b[0], *b[4:]))
    return rank[0][1:3]


class Look:
    def __init__(self, data, colours):
        self.data = data
        self.meshes = {k: R.mesh(k, m["v"], m["f"]) for k, m in data["meshes"].items()}
        self.paint = [R.lacquer(c) for c in colours]

    def draw(self, p, frames, offset=(0, 0, 0), turn=0):
        """Rest the chain on z=0, centred on offset (mm), turned about z."""
        a, size = math.radians(turn), self.data["pitch"]
        Z = np.array([[math.cos(a), -math.sin(a), 0], [math.sin(a), math.cos(a), 0], [0, 0, 1]])
        q = p @ Z.T
        F = [Z @ f for f in frames]
        mid = (q.max(0) + q.min(0)) / 2
        mid[2] = min(c[2] - np.abs(f[2]).sum() * .495 for c, f in zip(q, F))
        q = (q - mid) * size + np.array(offset)
        out = []
        for i, (c, f) in enumerate(zip(q, F)):
            M = np.eye(4)
            M[:3, :3], M[:3, 3] = f, c
            out.append(R.place(self.meshes[self.data["kinds"][i]], M, self.paint[i % len(self.paint)], f"cube {i + 1}"))
        for a, b in zip(q, q[1:]):
            if np.linalg.norm(b - a) > size * 1.05:
                R.rod(a, b, self.data["cord"] / 2, R.lacquer("ink"))
        return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--shot", default="all")
    ap.add_argument("--id", default="heart-1")
    ap.add_argument("--step", type=int, help="route step for the mid-fold pose")
    ap.add_argument("--backdrop", default="white", choices=["white", "retro"])
    ap.add_argument("--colours", default="red,pink")
    ap.add_argument("--samples", type=int, default=14)
    ap.add_argument("--width", type=int, default=1400)
    o = ap.parse_args()
    data = load(o.id)
    shots = ["brick", "half", "solved", "hero"] if o.shot == "all" else [o.shot]
    poses = {"brick": resting(data["brick"]), "solved": resting(data["solved"])}
    if {"half", "hero"} & set(shots):
        poses["half"] = half_open(data, o.step)
    for shot in shots:
        wide = shot == "hero"
        R.reset(o.width, round(o.width * (.75 if not wide else .4 if o.backdrop == "white" else .5)), o.samples)
        look = Look(data, o.colours.split(","))
        if wide:
            size = data["pitch"]
            # Even gaps between the three, whatever width the loose chain has.
            w = [np.ptp(poses[k][0][:, 0]) * size + size for k in ("brick", "half", "solved")]
            gap = 2.4 * size
            x0, x2 = -(w[1] + w[0]) / 2 - gap, (w[1] + w[2]) / 2 + gap
            objs = look.draw(*poses["brick"], (x0, 0, 0), 28)
            objs += look.draw(*poses["half"])
            objs += look.draw(*poses["solved"], (x2, 0, 0), -16)
            az, el = -90, 22
        else:
            objs = look.draw(*poses[shot])
            az, el = {"brick": (-58, 30), "half": (-80, 28), "solved": (-68, 16)}[shot]
        R.bpy.context.view_layer.update()
        R.studio(objs, 0, o.backdrop, az, sun=.85)
        if o.backdrop == "white":
            R.camera(objs, az, el, margin=1.1)
        else:
            R.camera(objs, az, 11, 38, 1.15 if wide else 1.5, .03 if wide else .09)
        R.shoot(f"{R.OUT}/snake-{shot}{'-retro' if o.backdrop == 'retro' else ''}.png", o.backdrop)


if __name__ == "__main__":
    main()
