// Moonlock. Six bitten moons lean over the edge of a loose lid.
//
// Rule. Moon i has six rim places, each bitten or whole. Two neighbours overlap, so
// at least one of them must show the other a bite. A moon turns only while both of its
// neighbours show it a bite. The lid comes out when all six show it a bite.
// Positions: turns[i] counts clicks clockwise from 0 to 5. Seen from moon i at
// turn t, bite k faces the lid when k = 3+t, the next moon clockwise when k = 4+t and
// the one before when k = 2+t, all modulo six.
(() => {
  "use strict";
  const {engines,random}=PuzzleLab, N=6**6, pow=[1,6,36,216,1296,7776], six=[0,1,2,3,4,5];
  const PREV=1,LID=2,NEXT=4;
  const views=bites=>six.map(t=>(bites[(2+t)%6]?PREV:0)|(bites[(3+t)%6]?LID:0)|(bites[(4+t)%6]?NEXT:0));
  const code=turns=>turns.reduce((s,t,i)=>s+t*pow[i],0), turnsOf=s=>six.map(i=>Math.floor(s/pow[i])%6);
  const before=i=>(i+5)%6, after=i=>(i+1)%6;
  const free=(V,o,i)=>!!(V[before(i)][o[before(i)]]&NEXT) && !!(V[after(i)][o[after(i)]]&PREV);
  const legal=(V,o)=>six.every(i=>(V[i][o[i]]&NEXT) || (V[after(i)][o[after(i)]]&PREV));
  const open=(V,o)=>six.every(i=>V[i][o[i]]&LID);

  // Distance in turns from every position to the nearest open one. One turn is any
  // number of clicks of one moon.
  const dist=new Int8Array(N), queue=new Int32Array(N);
  function explore(V) {
    dist.fill(-1); let n=0,h=0; const o=[0,0,0,0,0,0];
    const goals=V.map(v=>six.filter(t=>v[t]&LID));
    (function pick(i) { if (i===6) { if (legal(V,o)) { const s=code(o); dist[s]=0; queue[n++]=s; } return; } for (const t of goals[i]) { o[i]=t; pick(i+1); } })(0);
    while (h<n) {
      const s=queue[h++],d=dist[s]+1; let q=s; for (let i=0;i<6;i++) { o[i]=q%6; q=(q-o[i])/6; }
      for (let i=0;i<6;i++) if ((V[(i+5)%6][o[(i+5)%6]]&NEXT) && (V[(i+1)%6][o[(i+1)%6]]&PREV))
        for (let t=0,u=s-o[i]*pow[i];t<6;t++,u+=pow[i]) if (dist[u]<0) { dist[u]=d; queue[n++]=u; }
    }
    return {count:n,deepest:n?dist[queue[n-1]]:-1};
  }
  function route(V,start) {        // shortest, by walking down the distances
    const o=[...start],list=[]; let d=dist[code(o)];
    while (d>0) {
      let best=null;
      for (const i of six) if (free(V,o,i)) for (const k of [1,-1,2,-2,3]) {
        const t=(o[i]+k+6)%6, s=code(o)+(t-o[i])*pow[i];
        if (dist[s]===d-1 && (!best || Math.abs(k)<Math.abs(best.k))) best={i,k,t};
      }
      o[best.i]=best.t; list.push({i:best.i,k:best.k}); d--;
    }
    return list;
  }
  // ---- Generator ----
  // There are 253034 different sets of six moons, if turning or mirroring the whole ring
  // does not count. All were solved. 111740 can open, and the deepest needs 19 turns.
  // Most need 7 to 12, so random search finds those. The rest are listed here by the turns
  // they need. One letter is one moon, six letters are one set. Sets that leave few moons
  // free were left out, except at 18 and 19 turns, where all are listed.
  const necklaces={a:1,b:3,c:5,d:7,e:9,f:11,g:13,h:15,i:21,j:23,k:27,l:31};
  const rare={
    5:"dddhhhddhdhhddhhhhdhdhdhdhdhhhdhhdhhdhhhhhhhhhhh",
    6:"bhdhhhbhhdhhbhhhhhcddhhhcdhdhhcdhhdhcdhhhdcdhhhhchddhhchdhdhchdhhhchhdhhchhhhhddddhiddddhjddddjj"+
      "dddhdidddhdjdddhhidddhhjdddhhkdddhihdddhjhdddhjjdddhkhdddjdjdddjdkdddjhjdddjhkdddjjjdddkhkddfhhh"+
      "ddghhhddhddiddhddjddhdhiddhdhjddhdhkddhdihddhdjhddhdjjddhdkhddhfhhddhghhddhhdiddhhdjddhhdkddhhhi"+
      "ddhhhjddhhhkddhhihddhhjhddhhjjddhhkhddhjdjddhjdkddhjhjddhjhkddhjjhddhjjjddhkdjddhkdkddhkhjddhkhk"+
      "ddjddjddjddkddjdhjddjdhkddjdjjddjhdkddjhhjddjhhkddjhjjddjjdkddjjhkddjjjjddkdhkddkhhkdfdhhhdfhdhh"+
      "dfhhdhdfhhhhdghdhhdghhdhdghhhhdhdhdidhdhdjdhdhdkdhdhfhdhdhhidhdhhjdhdhhkdhdhihdhdhjhdhdhjjdhdhkh"+
      "dhdjdjdhdjdkdhdjhjdhdjhkdhdjjjdhdkdkdhdkhkdhfhhhdhghhhdhhdhidhhdhjdhhdhkdhhdjjdhhfhhdhhhdidhhhdj"+
      "dhhhdkdhhhhidhhhhjdhhhhkdhhhihdhhhjhdhhhjjdhhhkhdhhihhdhhjdjdhhjdkdhhjhhdhhjhjdhhjhkdhhjjhdhhjjj"+
      "dhhkdjdhhkdkdhhkhhdhhkhjdhhkhkdhjdhjdhjdhkdhjdjhdhjdjjdhjdkhdhjhdjdhjhdkdhjhhjdhjhhkdhjhjhdhjhjj"+
      "dhjhkhdhjjdjdhjjdkdhjjhjdhjjhkdhjjjhdhjjjjdhkdhkdhkdjjdhkdkhdhkhdjdhkhdkdhkhhjdhkhhkdhkhjjdhkhkh"+
      "djdjdjdjdjdkdjdjhjdjdjhkdjdjjjdjdkdkdjdkhkdjhhhjdjhhhkdjhhjjdjhjdkdjhjhjdjhjhkdjhjjjdjhkdkdjhkhj"+
      "djhkhkdjjdjjdjjhhkdjjhjjdjjjdkdjjjhkdjjjjjdkdkdkdkdkhkdkhhhkdkhjhkdkhkhkfhhhhhhhhhhihhhhhjhhhhhk"+
      "hhhhjjhhhjhjhhhjhkhhhjjjhhhkhkhhjhhjhhjhhkhhjhjjhhjjhkhhjjjjhhkhhkhjhjhjhjhjhkhjhjjjhjhkhkhjjhjj"+
      "hjjjhkhjjjjjhkhkhkjjjjjj",
    13:"bffkejbfgkejbfkkejbgfkejbggkejbgkkejbjbkekbjckbkbjeffkbjefgkbjefkkbjegfkbjeggkbjegkkbjekfkbjekgk"+
      "bjekkkbjfkekbjgkekbjkekkbjkkekbkejfkbkejgkbkejkkbkekjkbkjekkefffkjeffgkjeffjfkeffjgkeffjkkeffkfj"+
      "effkgjeffkjkeffkkjefgfkjefggkjefgjfkefgjgkefgjkkefgkfjefgkgjefgkjkefgkkjefjffkefjfgkefjfkkefjgfk"+
      "efjggkefjgkkefjkfkefjkgkefjkkfefjkkgefjkkkefkffjefkfgjefkfjkefkfkjefkgfjefkggjefkgjkefkgkjefkjfk"+
      "efkjgkefkjkfefkjkgefkjkkefkkfjefkkgjefkkjfefkkjkefkkkjegffkjegfgkjegfjfkegfjgkegfjkkegfkfjegfkgj"+
      "egfkjkegfkkjeggfkjegggkjeggjfkeggjgkeggjkkeggkfjeggkgjeggkjkeggkkjegjffkegjfgkegjfkkegjgfkegjggk"+
      "egjgkkegjkfkegjkgkegjkkfegjkkkegkffjegkfgjegkfjkegkfkjegkgfjegkggjegkgjkegkgkjegkjfkegkjgkegkjkf"+
      "egkjkkegkkfjegkkgjegkkjkegkkkjejfffkejffgkejffkkejfgfkejfggkejfgkkejfkfkejfkgkejfkkkejgffkejgfgk"+
      "ejgfkkejggfkejgggkejggkkejgkfkejgkgkejgkkkejkffkejkfgkejkfkkejkgfkejkggkejkgkkejkkfkejkkgkejkkkk"+
      "ekffjkekfgjkekfjfkekfjgkekfjkkekfkjkekgfjkekggjkekgjfkekgjkkekgkjkekjfkkekjgkkekjkkkekkjkk",
    14:"abjfkkabjgkkabjkfkabjkgkabjkkkablbkkablffkablfgkablfkkablgfkablggkablgkkablkfkablkgkablkkkafbfbj"+
      "afbfblafbgbjafbgblafbkbjafbkblafkbblagbfbjagbfblagbgbjagbgblagbkbjagbkblagkbblajbbkkajbfbkajbgbk"+
      "ajbkbkakbfblakbgblakbkblakkbblbbfkelbbgkelbbjefkbbjegkbbjekkbbjkekbbkeklbbkelkbbkfelbbkgelbbkkel"+
      "befkblbefkfjbefkflbefkgjbefkglbefkkjbefkklbeflkkbegkblbegkfjbegkflbegkgjbegkglbegkkjbegkklbeglkk"+
      "bekbkjbekbklbekblkbekfbjbekfblbekffjbekfflbekfgjbekfglbekfjkbekfkjbekfklbekflkbekgbjbekgblbekgfj"+
      "bekgflbekggjbekgglbekgjkbekgkjbekgklbekglkbekjfkbekjgkbekjkkbekkbjbekkblbekkfjbekkflbekkgjbekkgl"+
      "bekkjkbekkkjbekkklbekklfbekklgbekklkbeklbkbeklfkbeklgkbeklkkbfbfejbfbfelbfbgejbfbgelbfbjefbfbjeg"+
      "bfbjekbfbkejbfbkelbfblefbfblegbfblekbfejbkbfelbkbgejbkbgelbkbjekbkbkbkel",
    15:"abfkbjabfkblabfkfjabfkflabfkgjabfkglabfkkjabfkklabgkbjabgkblabgkfjabgkflabgkgjabgkglabgkkjabgkkl"+
      "abkbflabkbglabkbkjabkbklabkfbjabkfblabkffjabkfflabkfgjabkfglabkfkjabkfklabkgbjabkgblabkgfjabkgfl"+
      "abkggjabkgglabkgkjabkgklabkkbjabkkblabkkfjabkkflabkkgjabkkglabkkkjabkkklbbkbelbejbffbejbfgbejbfk"+
      "bejbgfbejbggbejbgkbejbkfbejbkgbejbkkbejfbkbejfffbejffgbejffkbejfgfbejfggbejfgkbejfkfbejfkgbejfkk"+
      "bejgbkbejgffbejgfgbejgfkbejggfbejgggbejggkbejgkfbejgkgbejgkkbejkbkbejkffbejkfgbejkfkbejkgfbejkgg"+
      "bejkgkbejkkfbejkkgbejkkkbelbffbelbfgbelbfkbelbgfbelbggbelbgkbelbkfbelbkgbelbkkbelfbkbelfffbelffg"+
      "belffkbelfgfbelfggbelfgkbelfkfbelfkgbelfkkbelgbkbelgffbelgfgbelgfkbelggfbelgggbelggkbelgkfbelgkg"+
      "belgkkbelkbkbelkffbelkfgbelkfkbelkgfbelkggbelkgkbelkkfbelkkgbelkkk",
    16:"abfbjbabfblbabffjbabfflbabfgjbabfglbabgbjbabgblbabgfjbabgflbabggjbabgglbabjbkbabjfkbabjgkbabjkkb"+
      "abkblbabkflbabkglbabkklbbebfbjbebfblbebffjbebfflbebfgjbebfglbebfkjbebfklbebgbjbebgblbebgfjbebgfl"+
      "bebggjbebgglbebgkjbebgklbebjbkbebjfkbebjgkbebjkkbebkblbebkflbebkglbebkkl",
    17:"abbfbjabbfblabbffjabbfflabbfgjabbfglabbgbjabbgblabbgfjabbgflabbggjabbgglabbkbjabbkblabbkfjabbkfl"+
      "abbkgjabbkglabbkkjabbkklbbejbfbbejbgbbejbkbbejffbbejfgbbejfkbbejgfbbejggbbejgkbbejkfbbejkgbbejkk"+
      "bbelbfbbelbgbbelbkbbelffbbelfgbbelfkbbelgfbbelggbbelgkbbelkfbbelkgbbelkk",
    18:"abbfjbabbflbabbgjbabbglbabbkjbabbklbbbebjfbbebjgbbebjkbbeblfbbeblgbbeblk",
    19:"abbbfjabbbflabbbgjabbbglabbbkjabbbklbbbejfbbbejgbbbejkbbbelfbbbelgbbbelk"};
  function named(word,turn,flip) {
    let moons=[...word].map(c=>six.map(k=>necklaces[c]>>k&1));
    if (flip) moons=moons.reverse().map(b=>six.map(k=>b[(6-k)%6]));
    return six.map(i=>moons[(i+turn)%6]);
  }
  const count=b=>b.reduce((x,y)=>x+y,0);
  // Moons free to turn, averaged over every position that can be reached.
  function looseness(V,n) {
    let f=0,m=0; for (let k=0;k<n;k+=7) { const o=turnsOf(queue[k]); m++; for (const i of six) if (free(V,o,i)) f++; }
    return f/m;
  }
  // The start is always one of the hardest positions. Of those take one that keeps many
  // moons free along the way and where the lid already looks nearly open.
  function opening(V,n,deepest,rand) {
    const ends=[]; for (let k=n-1;k>=0 && dist[queue[k]]===deepest;k--) ends.push(queue[k]);
    let best=null;
    for (let j=0;j<Math.min(16,ends.length);j++) {
      const start=turnsOf(ends[rand(ends.length)]),o=[...start],way=route(V,start); let f=0;
      for (const {i,k} of way) { f+=six.filter(j=>free(V,o,j)).length; o[i]=(o[i]+k+6)%6; }
      const score=f/way.length+.25*six.filter(i=>V[i][start[i]]&LID).length;
      if (!best || score>best.score) best={score,start,onRoute:f/way.length};
    }
    return best;
  }
  // [fewest turns, most turns, moons free on average, sets to compare]
  const levels=[[10,12,2.6,3],[15,16,0,1],[17,17,0,1],[18,19,0,1]];
  function search(lo,hi,loose,want,seed) {
    const rand=random(seed), listed=[]; let best=null,good=0;
    if (hi<7 || lo>12) for (let n=lo;n<=hi;n++) listed.push(...((rare[n]||"").match(/.{6}/g)||[]));
    for (let tries=0;tries<4000;tries++) {
      const moons=listed.length?named(listed[rand(listed.length)],rand(6),rand(2)):
        six.map(()=>{ for (;;) { const b=six.map(()=>rand(2)); if (count(b)>1 && count(b)<5) return b; } });
      const V=moons.map(views), {count:n,deepest}=explore(V);
      if (deepest<lo || deepest>hi) continue;
      const f=looseness(V,n);
      if (!listed.length && f<loose-(tries>1500?.5:0)) continue;
      const kinds=new Set(moons.map(b=>Math.min(...six.map(r=>six.reduce((s,k)=>s*2+b[(k+r)%6],0))))).size, score=f+.25*kinds;
      if (!best || score>best.score) best={score,moons,deepest,count:n,choices:+(5*f).toFixed(1),...(({start,onRoute})=>({start,onRoute}))(opening(V,n,deepest,rand))};
      if (++good>=want) break;
    }
    if (!best) throw Error("No set of moons found. Allow a wider range of turns.");
    return best;
  }

  // ---- The moving model ----
  const hour=i=>2*i+1, words=["","one click","two clicks","half a turn"], step=Math.PI/3;
  const spoken=(i,k)=>"Turn the moon at "+hour(i)+" o'clock "+words[Math.abs(k)]+(Math.abs(k)===3?".":k>0?" to the right.":" to the left.");
  function rigFor(layout,solution) {
    const V=layout.moons.map(m=>views(m.bites)), start=layout.moons.map(m=>m.start);
    const spot=i=>{ const a=(60-60*i)*Math.PI/180; return [36.25*Math.cos(a),36.25*Math.sin(a),0]; };
    const turned=(i,t,extra=0)=>({rotate:-(t-start[i]+extra)*step,pivot:spot(i)}), both=(i,move)=>({["Moon "+hour(i)]:move,["Edge "+hour(i)]:move});
    const pose=s=>Object.assign({},...six.filter(i=>s.turns[i]!==start[i]).map(i=>both(i,turned(i,s.turns[i]))),s.out?{Lid:false}:{});
    const aside={dx:80,dy:-12,dz:-3}, away=s=>s.out?{Lid:aside}:{};
    const moves=s=>{
      if (s.out) return [{id:"back",to:{...s,out:false},say:"Put the lid back.",path:[{Lid:{dz:30}},{Lid:{dz:0}}]}];
      const list=[];
      for (const i of six) if (free(V,s.turns,i)) for (const k of [1,-1,2,-2,3])
        list.push({id:hour(i)+(k>0?"+":"")+k,to:{...s,turns:s.turns.map((t,j)=>j===i?(t+k+6)%6:t)},say:spoken(i,k),path:[{},both(i,turned(i,s.turns[i],k))]});
      if (open(V,s.turns)) list.push({id:"lift",to:{...s,out:true},say:"Lift out the lid.",path:[{},{Lid:{dz:30}},{Lid:false}]});
      return list;
    };
    const blocked=s=>{
      const list=[],F=six.map(i=>free(V,s.turns,i)), shut=!open(V,s.turns), add=(id,...path)=>list.push({id,path});
      for (const i of six) {
        const j=after(i);
        if (!F[i]) for (const k of [1,-1]) add(hour(i)+(k>0?" right":" left"),{},both(i,turned(i,s.turns[i],k)));
        add(hour(i)+" lift out",{},both(i,{...turned(i,s.turns[i]),dz:12}));
        // Stop a moon between two clicks, then try the next one, or the lid.
        if (F[i]) {
          const half=both(i,turned(i,s.turns[i],.5));
          for (const k of [1,-1]) add(hour(j)+" while "+hour(i)+" is half-way "+k,half,both(j,turned(j,s.turns[j],k)));
          add("lid while "+hour(i)+" is half-way",half,{Lid:{dz:20}});
        }
      }
      // Two neighbours turned at once, the same way or like gears. One pair per position, as
      // this is slow to sweep. Half-way both show a horn. test.js covers every pair and speed.
      const i=(s.turns[0]+s.turns[2])%6, j=after(i), k=s.turns[1]%2?.5:-.5;
      list.push({id:hour(i)+" and "+hour(j)+" at once "+(k>0?"the same way":"like gears"),dense:true,path:[{},{...both(i,turned(i,s.turns[i],.5)),...both(j,turned(j,s.turns[j],k))}]});
      if (!s.out) add("take the gem",{},{Gem:{dz:20}});
      if (!s.out && shut) {
        add("pull the lid",{},{Lid:{dz:20}});
        const i=six.find(i=>!(V[i][s.turns[i]]&LID)), [x,y]=spot(i), L=Math.hypot(x,y);
        add("pull the lid off centre",{Lid:{dx:-.3*x/L,dy:-.3*y/L}},{Lid:{dx:-.3*x/L,dy:-.3*y/L,dz:20}});
        add("tip the lid",{},{Lid:{rotate:.6,axis:[-y/L,x/L,0],pivot:[20*x/L,20*y/L,22.4]}});
      }
      return list;
    };
    const first={turns:start,out:false}; let end=first;
    for (const id of solution.slice(0,-1)) end=moves(end).find(m=>m.id===id).to;
    // Where fingers push. A moon at its outer rim. The lid under the middle of its handle, or
    // at one leg of it, which is the worst likely place.
    const grip=name=>{
      if (name==="Lid") return [[0,0,37.5],[11.4,0,32]];
      const i=six.find(i=>name==="Moon "+hour(i)||name==="Edge "+hour(i)); if (i===undefined) return null;
      const [x,y]=spot(i); return [[x*56/36.25,y*56/36.25,26]];
    };
    return {start:first,solution,pose,away,moves,blocked,grip,won:s=>s.out,
      show:{start:pose(first),half:pose(end),win:{...pose(end),Lid:aside}},
      press:{"Moon*|Latch ring":1.1,"Moon*|Edge*":.15,"Top plate|Box":.3},
      twist:{"Latch ring":{rotate:-8.2/36.25,axis:[0,0,1],pivot:[0,0,0]}},directions:["+z","-z"]};
  }

  // given: {search,parts} from an earlier call with the same settings, to save time.
  function build(p,level,seed,given) {
    const [,,loose,want]=levels[level], found=given?.search||search(p.fewest,Math.max(p.fewest,p.most),loose,want,seed);
    const layout={moons:found.moons.map((bites,i)=>({bites,start:found.start[i]})),turns:found.deepest,choices:found.choices,positions:found.count};
    const V=found.moons.map(views); explore(V);
    const way=route(V,found.start), ids=[...way.map(({i,k})=>hour(i)+(k>0?"+":"")+k),"lift"];
    const mesh=globalThis.MoonlockMesh, parts=given?.parts||(mesh?mesh.parts(layout,p):[]), rig=rigFor(layout,ids), n=way.length;
    return {layout,parts,rig,path:ids,keep:{search:found},
      walkthrough:globalThis.PuzzleRig?PuzzleRig.walkthrough(parts,rig,{start:"Six moons lean over the lid. A gem is locked in under it.",end:"The moons are open. Tip the gem into your hand."}):[],
      startText:"The lid is in and rattles. The gem shows between its claws. The moons stand as in the picture, with the star at the top.",
      winText:"The lid is off and the gem is yours.",
      setupText:"Put the gem in its nest. Turn all six bites to the lid and drop it in. Then follow the solution backwards, or just turn moons at random.",
      metric:[n,"turns"],secondary:[6,"moons"],
      difficulty:{metric:"turns",value:n,unit:"turns"},
      difficultyNote:"At least "+n+" turns from this start. Along the way about "+Math.round(found.onRoute)+" of the six moons are free each time.",
      rules:"Turn one moon at a time. It clicks six times a round. Red marks a bite. A moon turns only while red hugs it from both sides. When red hugs the lid from all six sides, lift it by the middle of its handle and take the gem. If a moon stops early, bring its neighbours to their clicks. Do not force anything.",
      print:"Print two plates, without supports. Plate 1: box, top plate and ring. Plate 2: moons, red edges, lid and gem. Moons, top plate and gem lie face down. Press each red edge into the back of the moon it fits. Its dots count one to six. Dot one goes right of the star, the rest follow clockwise. Wax helps the clicks.",
      solution:way.map(({i,k},j)=>(j+1)+". "+spoken(i,k)).join(" ")+" Lift out the lid.",
      reusable:false};
  }
  engines.moonlock={
    title:"Moonlock",subtitle:"Get the gem out",
    fields:[["fewest","Fewest turns",5,19,1],["most","Most turns",5,19,1]],
    printFields:[["clearance","Gap per side (mm)",.15,.6,.05],["grip","Click strength (mm)",0,.3,.05]],
    defaults:level=>({fewest:levels[level][0],most:levels[level][1],clearance:.35,grip:.15}),
    build,
    page:{
      note:"Every seed bites the moons in new places, and the bites are the whole puzzle. Six moons can ask for 19 turns at most.",
      steps:r=>["Turn a moon at its rim with a fingertip. Every moon clicks six times a round.",
        "Red marks a bite. A moon turns only while red hugs it from both sides.",
        "Turn moons until red hugs the lid from all six sides. The shortest way takes "+r.metric[0]+" turns.",
        "You win when the lid lifts out. Tip the gem into your hand."],
      info:r=>"6 moons · "+r.metric[0]+" turns",
      kit:()=>"A full set takes two plates of 220 mm. A new seed needs only six new moons and their red edges."
    }
  };
  globalThis.Moonlock={views,explore,route,free,legal,open,code,turnsOf,search,named,rare,levels,dist,queue,PREV,LID,NEXT};
  if (typeof module==="object" && module.exports) module.exports=globalThis.Moonlock;
})();
