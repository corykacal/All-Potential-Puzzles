// Roundup floor: a hand calculation of the round dots that bring the ducks back into line. node floor.js
// Lengths in mm, forces in duck weights. Coulomb friction, rigid parts, and no turning of a duck.
"use strict";
const D={cell:22,dot:4.6,foot:16.8,dotHigh:1.6,wall:4,wallFrom:1.9,wallTo:7.9,body:16.8,belly:21.6,bellyFrom:9,ramp:12,fence:.3};
const rad=Math.PI/180;
function floor(d=D){
  const gap=(d.cell-d.dot-d.foot)/2;         // free play of a foot between two dots, each side
  const reach=(d.dot+d.foot)/2;              // from the middle of a dot to the middle of a foot that touches it
  const play=(d.cell-d.wall-d.body)/2;       // free play of a duck between two walls, each side
  const space=d.cell-d.belly;                // between the bellies of two ducks that stand right
  // A duck pushed by a wall stops up to play+fence too far on. Each duck in front of another stops `space` further back.
  const ahead=play+d.fence,behind=ducks=>(ducks-1)*space-play+d.fence,push=Math.max(ahead,behind(4));
  return{gap,reach,play,space,ahead,behind,push};
}
// A foot that is `off` out of line meets the dot at this angle. It slips in when the angle is below 90 - 2 atan(mu).
const angle=(off,d=D)=>{const f=floor(d),q=Math.max(0,off-f.gap);return Math.acos(1-q/f.reach)/rad;};
const limit=mu=>90-2*Math.atan(mu)/rad;
const allowed=(mu,d=D)=>{const f=floor(d);return f.gap+f.reach*(1-Math.cos(Math.max(0,limit(mu))*rad));};
// Push on a duck while it slips past a dot: friction on the floor, on the dot and on the pushing face.
function force(off,mu,d=D){
  const t=angle(off,d)*rad,s=Math.sin(t),c=Math.cos(t);
  if(off<=floor(d).gap)return mu;
  // the duck moves along the dot, so the floor pulls back along (s, c) across and along the lane
  const across=mu*s,along=mu*c,left=c-mu*s-mu*(s+mu*c);
  if(left<=0)return Infinity;
  const dot=(across+mu*along)/left;
  return along+dot*(s+mu*c);
}
// A passing duck or wall moves a standing duck out of its way and drags it along by this much per mm.
const drag=(mu,d=D)=>Math.tan(d.ramp*rad+Math.atan(mu));
// The largest error that can build up: a push sets one direction, a pass turns error in one direction into the other.
function worst(mu,d=D){
  const f=floor(d),r=drag(mu,d);let e=f.push;
  for(let n=0;n<100;n++){const next=Math.max(f.push,f.gap+r*Math.max(0,f.push+f.gap-f.space),f.space-f.gap+r*Math.max(0,e+f.gap-f.space));if(Math.abs(next-e)<1e-9)break;e=next;}
  return e;
}
// Highest push that cannot tip a duck over its front edge. The pushing face holds the rising back edge by friction.
const tip=(mu,d=D)=>{const arm=d.bellyFrom-mu*(d.foot+d.belly)/2;return arm<=0?Infinity:d.foot/2/arm;};
// For comparison: a hollow that centres a duck by its weight alone.
const hollow=(slope,mu)=>({works:slope>Math.atan(mu)/rad,force:Math.tan(slope*rad+Math.atan(mu))});
module.exports={D,floor,angle,limit,allowed,force,drag,worst,tip,hollow};
if(require.main===module){
  const f=floor(),n=x=>x===Infinity?"none":x.toFixed(2);
  console.log(`play at the dots ${n(f.gap)}, at the walls ${n(f.play)}, between bellies ${n(f.space)}; out of line after a push: first duck ${n(f.ahead)} ahead, fourth ${n(f.behind(4))} behind`);
  console.log("friction | worst error | error the dots can take | push in line | push at the worst error | push that tips | hollow of 40 degrees: push");
  for(const mu of[.2,.3,.4,.5,.6])console.log(mu,"|",n(worst(mu)),"|",n(allowed(mu)),"|",n(force(0,mu)),"|",n(force(worst(mu),mu)),"|",n(tip(mu)),"|",n(hollow(40,mu).force));
}
