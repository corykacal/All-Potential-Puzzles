"""Pictures of Pockets from its export meshes and a solved board.

    python render_pockets.py [start mid solved card]     all four when none is named

pockets.js gives the board and plays its own solution. pockets-mesh.js gives
every part its place. Colours are the engine's, seen through the site's paints.
"""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import render_common_sk as R  # noqa: E402

BOARD = "easy-42"       # an entry of boards.json
ANGLES = (46, 0, -24)   # tilt, roll and spin, as in art/render_workshop_icons.py
TILTED = .4             # how far the roll has gone in the middle picture

EXPORT = r"""
const fs=require("fs"),vm=require("vm"),[,name,t]=process.argv, here="lab/snake-cube/pockets/";
globalThis.window=globalThis;
for (const f of ["docs/core.js","docs/geometry.js",here+"pockets.js",here+"pockets-shapes.js",here+"pockets-mesh.js"])
  vm.runInThisContext(fs.readFileSync(f,"utf8"),{filename:f});
const layout=JSON.parse(fs.readFileSync(here+"boards.json","utf8")).boards.find(b=>b.id===name);
if (!layout) throw Error("No board "+name);
const kit=PocketsMesh.kit(layout), count=s=>[...Array(6).keys()].filter(i=>s.filled>>i&1).length;
const states=[PocketsGame.start(layout)];
for (const d of layout.path) {
  const next=PocketsGame.step(states.at(-1),d);
  if (!next) throw Error("The stored path breaks a rule");
  states.push(next);
}
if (count(states.at(-1))!==6) throw Error("The stored path does not fill the cube");
// The roll that takes the third peg: two are aboard, one waits under the cube.
const roll=states.findIndex((s,i)=>count(s)===2 && count(states[i+1])===3);
const put=s=>PocketsMesh.place(kit,layout,s);
const out={start:put(states[0]),mid:PocketsMesh.tip(put(states[roll]),states[roll],layout.path[roll],+t),solved:put(states.at(-1))};
// For the icon, the cube alone with the two pegs it has taken by then.
const cube=put(states[roll]), middle=cube[1].center, half=cube[1].size[0]/2;
out.icon=cube.filter((p,i)=>i>0 && p.center.every((x,d)=>Math.abs(x-middle[d])<half));
for (const k in out) out[k]=out[k].map(part=>{const {v,f,color}=PuzzleGeometry.assemble(part); return {name:part.name,v,f,color};});
console.log(JSON.stringify({...out,step:roll+1,dir:layout.path[roll]}));
"""


def add(stage, parts):
    return [stage.put(str(i), part, part["color"]) for i, part in enumerate(parts)]


def scene(name, status):
    data = R.run_node(EXPORT, BOARD, TILTED)
    stage = R.Set(466, 300, 3.66, edge=.012, lens=2.2, samples=20)
    R.place(add(stage, data[name]), ANGLES, 3.3, 2.16)
    stage.frame(R.PICTURES/{"start": "pockets.png", "mid": "pockets-mid.png", "solved": "pockets-solved.png"}[name], "Pockets", status)


def card():
    """The start for the readme card. The icon shows the cube alone, or its pockets vanish at 48 pixels."""
    data = R.run_node(EXPORT, BOARD, TILTED)
    stage = R.card_set()
    R.place(add(stage, data["start"]), (50, 0, -24), 2.06, 1.42, (0, .01))
    R.save_card(stage, "pockets", "Pockets", "Fill every pocket")
    stage = R.card_set()
    R.place(add(stage, data["icon"]), (32, 0, -32), 2.06, 1.42)
    R.save_icon(stage.film(), "pockets")


JOBS = {
    "start": lambda: scene("start", "The star has clicked in. Five pockets are still empty."),
    "mid": lambda: scene("mid", "Roll onto a peg and the cube takes it along."),
    "solved": lambda: scene("solved", "Every pocket is full."),
    "card": card,
}

if __name__ == "__main__":
    for job in sys.argv[1:] or JOBS:
        JOBS[job]()
