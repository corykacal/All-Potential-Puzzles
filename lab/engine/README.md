# Puzzle engine kit

Everything a new printable puzzle needs, from a rule to a part that fits. Plain
Node, no packages.

| Command | What it does |
|---|---|
| `node lab/engine/look.js classics/gears 42` | Draws the puzzle in about a second. `--view top`, `--poses start,win`, `--film 6`, `--plate 1`, `--one 1`, `--explode .5` |
| `node lab/engine/check.js classics/gears 42` | Says whether it is ready to print, and why not |
| `node lab/engine/check.js FOLDER --many 5` | Generates and replays 5 seeds at each of the 4 levels |
| `node lab/engine/test.js` | Tests the kit itself |

`FOLDER` holds `ID.js` and `ID-mesh.js`, where ID is also the folder's name. A puzzle that is
already on the website goes by its id alone, as in `node lab/engine/check.js relay`.

## What the checker asks

0. Does the engine give the page everything it shows?
1. Does every part print without supports? It slices each part at 0.2 mm and looks for
   islands, overhangs past 45 degrees, ceilings over 20 mm and walls under 1.2 mm.
2. Does it go together? It takes the finished object apart by straight pulls, plus any
   twist the rig lists, and prints the order.
3. Do the legal moves run free, and does plastic stop every blocked one? Pushes and turns
   are swept exactly, so nothing between two steps is skipped. A stop must overlap by at
   least 0.6 mm.
4. Does all of that still hold with every gap 0.15 mm smaller and 0.2 mm larger?

These are digital checks. They say nothing about how a print feels in the hand.

## Shapes

`docs/solid.js` gives `PuzzleSolid`. Regions are arrays of loops of `[x,y]` in mm.

- `layers([{region,z0,z1},...])` stacks flat slabs into one closed solid.
- `stack([{region,z0,z1,c0,c1,rim,step},...],{creases})` does the same, but `z0` and `z1` may
  be functions of `(x,y)`. Use it for domes, scoops, ribs, 45 degree lips and dovetails.
  `c0` and `c1` are 45 degree chamfers along the bottom and top outline. `rim` picks the
  loops that get one. `step` is the point spacing on curved faces. `creases` are
  polylines where a height function bends.
- `union difference intersection offset stroke disc rect transform area within distance`
  work on regions.

Every part must be one closed shell. Two shells, a sealed hollow or crossing heights
throw an error that says where.

## An engine

`ID/ID.js` is the rule, the solver and the generator. `ID/ID-mesh.js` is the plastic. Both are
plain scripts in a closure, so the page can load them. Use `if (typeof require==="function")`
around any `require`.

```js
PuzzleLab.engines.ID={
  title:"Dome",                          // at most 11 letters
  subtitle:"Make one smooth hill",       // the goal, at most 24 letters
  fields:[["minimum","Fewest turns",4,40]],        // id, label, min, max, step
  printFields:[["pitch","Post pitch (mm)",36,46,1],["clearance","Gap per side (mm)",.15,.6,.05]],
  defaults:(level,size)=>({...}),                  // level 0..3, size 0..2
  build(params,level,seed) {
    return {layout,parts,rig,walkthrough,path,startText,winText,setupText,
      metric:[30,"turns"],secondary:[7,"posts"],
      difficulty:{metric:"turns",value:30,unit:"turns"},difficultyNote,
      rules,print,solution,reusable:false};
  },
  page:{
    note:"One or two sentences for the settings panel.",
    steps:result=>["Four short lines.","How to set up.","What one move is.","What winning looks like."],
    info:result=>"7 posts · 30 turns",
    kit:result=>"What a new seed needs printed again."
  }
};
```

`parts` come from `PuzzleGeometry.part(name,mesh,color,center,rotate,invert)` with a unique name
each, standing at the start position. The mesh is given the way it prints, flat side down.
`center` is the middle of the part in the puzzle, `rotate` turns it about the vertical, and `invert`
turns it upside down. Use `PuzzleLab.random(seed)` for every random choice, and the
colours in `PuzzleLab.colors` and `PuzzleLab.dark`.

Aim for under 2 seconds per puzzle on levels 0 to 2, and under 10 on level 3.

## The rig

`result.rig` is the moving model. The checker sweeps it, and the page plays it.

```js
rig:{
  start,                     // any plain value that JSON can hold
  solution:[ids],            // moves from start to a win
  won:state=>bool,
  pose:state=>({"Post 1":{rotate:Math.PI/3,pivot:[41,0,0]},"Ring":false}),
  moves:state=>[{id:"1+",to:next,say:"Turn post 1 one step to the left.",
                 path:[{},{"Post 1":{rotate:Math.PI/3,pivot:[41,0,0]}}]}],
  blocked:state=>[{id:"2-",path:[{},{"Post 2":{rotate:-Math.PI/3,pivot:[20,36,0]}}]}],
  show:{start:{...},win:{...}},          // named poses for pictures
  press:{"Cap|Post*":.3},                // pairs that flex past each other, in mm
  twist:{"Pin*":{rotate:Math.PI/2,axis:[0,0,1],pivot:[0,0,0]}},  // turn to unlock, then pull
  together:[["Lid","Knob"]],             // parts that come off as one
  directions:["+z","-z"]                 // pulls worth trying, all six by default
}
```

- A pose moves a part from where it stands in `parts`: `{rotate,pivot,axis,dx,dy,dz}` turns about a
  line and then shifts. `{matrix,t}` also works. `false` means the part is off the puzzle.
- `path` lists way-points. Each names only the parts that change. The first is where the move
  begins. Split a move wherever the line it turns about changes.
- `blocked` lists what a player will try and what must not work. Be thorough here. Include
  turning the wrong way, pulling a part straight up, and pushing past a stop.
- For moves of free-form pieces give matrices and set `dense:true` with close way-points.

`PuzzleRig.walkthrough(parts,rig,{start,end})` builds `result.walkthrough` from the rig.

## What a finished puzzle has

`ID.js`, `ID-mesh.js`, `test.js` and `README.md` in `lab/engine/ID/`, and pictures of the start and the win.
`test.js` proves the rule with a second, separate solver, replays the solution, and includes a
case that must fail. The README gives the theorem it comes from, the rule, what was checked
and what was not.
