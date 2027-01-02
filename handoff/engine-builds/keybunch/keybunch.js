// Key Bunch. Three jagged keys share one tight ring. Free the gold key.
//
// The ring can sit at a few heights. Stop s of a key leaves it the heights
// lo[s] to hi[s]: a tooth pointing up needs the ring high, a tooth pointing down
// needs it low. All three keys are in the same ring, so at every moment one
// height must suit all of them. The other two keys end in a tooth too tall for
// the ring, so only the gold key can ever leave. That is the shared height law of
// research/travel/height_bounds.md.
(() => {
  "use strict";
  const {engines,random}=PuzzleLab,range=n=>Array.from({length:n},(_,i)=>i),BIG=99,GOLD=2;
  // Lowest and highest ring that key i allows at stop s. The stop after the last
  // is off for the gold key. On the other two it is the tall tooth, which points up
  // on the clover key and down on the square one.
  const needs=(layout,i,s)=>s<0?[BIG,-BIG]:s<layout.stops?[layout.keys[i].lo[s],layout.keys[i].hi[s]]:i===GOLD?[-BIG,BIG]:i?[0,-BIG]:[BIG,layout.levels-1];

  // ---- solver ------------------------------------------------------------
  // A place is [a,b,c]: the stop of each key that is inside the ring, 0 is home.
  // The gold key is c, and it is off at `stops`. One slide moves one key one way,
  // any distance.
  // With lean, the ring may also tip so that its upper bar stands over one stop
  // and its lower bar over the next one. That costs one tooth step of room.
  function solve(layout,{lean=false,start=[0,0,0],path=true}={}) {
    const L=layout.stops,W=L+1,n=3,T=lean?3:1,size=W**n,pow=range(n).map(i=>W**i);
    // low[t][i][s] and top[t][i][s]: lowest and highest ring at stop s, tipped way t.
    // Left of home the lower bar stands at the shoulder, which a tipped ring may touch.
    const low=range(T).map(()=>range(n).map(i=>range(W).map(s=>needs(layout,i,s)[0])));
    const top=range(T).map(t=>range(n).map(i=>range(W).map(s=>{ const u=s-[0,1,-1][t]; return u<0?BIG:u>L?(i===GOLD?BIG:-BIG):needs(layout,i,u)[1]; })));
    const seen=new Int32Array(size*T).fill(-1),from=path?new Int32Array(size*T).fill(-1):null,x=new Int32Array(n);
    const fits=t=>{ let l=-BIG,h=BIG; for (let i=0;i<n;i++) { l=Math.max(l,low[t][i][x[i]]); h=Math.min(h,top[t][i][x[i]]); } return l<=h-(t?1:0); };
    const tips=t=>{ let l=-BIG,h=BIG; for (let i=0;i<n;i++) { l=Math.max(l,low[0][i][x[i]]); h=Math.min(h,top[0][i][x[i]],top[t][i][x[i]]); } return l<=h-1; };
    const s0=start.reduce((a,s,i)=>a+s*pow[i],0); start.forEach((s,i)=>{ x[i]=s; });
    if (!fits(0)) return null;
    let now=[s0],cost=0,places=0,ways=0,goal=-1; seen[s0]=0;
    while (now.length && goal<0) {
      const next=[];
      for (let q=0;q<now.length;q++) {
        const u=now[q],v=u%size,t=(u-v)/size;
        for (let i=0,r=v;i<n;i++) { x[i]=r%W; r=(r-x[i])/W; }
        if (x[GOLD]===L) { goal=u; break; }
        if (!t) places++;
        if (T>1) for (const w of t?[0]:[1,2]) { const k=v+w*size; if (seen[k]<0 && tips(t||w)) { seen[k]=cost; if (from) from[k]=u; now.push(k); } }
        for (let i=0;i<n;i++) {
          let l=-BIG,h=BIG; for (let j=0;j<n;j++) if (j!==i) { l=Math.max(l,low[t][j][x[j]]); h=Math.min(h,top[t][j][x[j]]); }
          const A=low[t][i],B=top[t][i],need=t?1:0;
          for (const e of [-1,1]) for (let y=x[i],k=u;;) {
            const z=y+e; if (z<0 || z>L || Math.max(l,A[y],A[z])>Math.min(h,B[y],B[z])-need) break;
            y=z; k+=e*pow[i]; if (!t && Math.abs(y-x[i])===1) ways++;
            if (seen[k]<0) { seen[k]=cost+1; if (from) from[k]=u; next.push(k); }
          }
        }
      }
      now=next; cost++;
    }
    if (goal<0) return {slides:Infinity,places};
    const out={slides:seen[goal],places,ways:ways/places};
    if (from) { const r=[]; for (let k=goal;k>=0;k=from[k]) { let v=k%size; const p=[]; for (let i=0;i<n;i++) { p.push(v%W); v=Math.floor(v/W); } r.push(p); } out.route=r.reverse().filter((p,i,a)=>!i || p.join()!==a[i-1].join()); }
    return out;
  }
  // Every place that can be reached while the gold key is still on the ring.
  function survey(layout) {
    const L=layout.stops,seen=new Map([["0,0,0",0]]),list=[[0,0,0]]; let links=0;
    for (const s of list) for (const m of steps(layout,s)) {
      links++; if (m.to[GOLD]===L) continue;
      const k=m.to.join(); if (!seen.has(k)) { seen.set(k,seen.get(s.join())+1); list.push(m.to); }
    }
    return {places:list.length,ways:links/list.length,list};
  }
  const meet=(...r)=>[Math.max(0,...r.map(x=>x[0])),Math.min(...r.map(x=>x[1]))];
  const heights=(layout,s,skip=-1)=>meet([0,layout.levels-1],...s.map((x,i)=>i===skip?[-BIG,BIG]:needs(layout,i,x)));
  // Ring heights at which key i can pass between stops a and b with the rest standing still.
  const pass=(layout,s,i,a,b)=>meet(heights(layout,s,i),needs(layout,i,a),needs(layout,i,b));
  function steps(layout,s) {
    const out=[];
    for (const i of range(3)) for (const e of [1,-1]) {
      const b=s[i]+e; if (s[i]>=layout.stops || b<0 || b>layout.stops) continue;
      const [l,h]=pass(layout,s,i,s[i],b); if (l<=h) out.push({i,e,to:s.map((x,j)=>j===i?b:x)});
    }
    return out;
  }

  // ---- generator ---------------------------------------------------------
  const smooth=k=>k.lo.every((l,s)=>!s || Math.max(l,k.lo[s-1])<=Math.min(k.hi[s],k.hi[s-1]));
  function blank(rand,L,H) {
    for (;;) { const k={lo:[],hi:[]}; for (let s=0;s<L;s++) { const p=rand(H),q=rand(H); k.lo.push(Math.min(p,q)); k.hi.push(Math.max(p,q)); } if (smooth(k)) return k; }
  }
  // A tipped ring can slip past teeth that no level ring passes, so a way out with
  // the ring tipped does not promise one by the rule.
  const open=q=>Number.isFinite(solve(q,{path:false}).slides);
  // Start from random teeth, recut one to three stops at a time and keep what
  // lengthens the shortest way out, then what leaves more places to wander.
  function carve(stops,levels,aim,seed,limit=60000) {
    const rand=random(seed),score=q=>{ const r=solve(q,{lean:true,path:false}); return !r || !Number.isFinite(r.slides) || !open(q)?-1:r.slides; };
    let best=null,top=-1;
    for (let n=0;n<limit && top<aim;) {
      let now={stops,levels,keys:range(3).map(()=>blank(rand,stops,levels))},s=score(now);
      for (let still=0;still<1500 && n<limit && s<aim;still++) {
        const next={stops,levels,keys:now.keys.map(k=>({lo:k.lo.slice(),hi:k.hi.slice()}))};
        for (let m=1+rand(3);m--;) { const k=next.keys[rand(3)],x=rand(stops),p=rand(levels),q=rand(levels); k.lo[x]=Math.min(p,q); k.hi[x]=Math.max(p,q); }
        if (!next.keys.every(smooth)) continue;
        n++; const t=score(next); if (t<s) continue;
        if (t>s) still=0; now=next; s=t;
      }
      if (s>top) { top=s; best=now; }
    }
    return {layout:best,slides:top};
  }
  // Key sets found by a long search, one digit for the lowest and one for the
  // highest ring at each stop. A seed swaps the keys, turns them over and then
  // recuts tooth after tooth, as long as the way out stays long enough.
  const bases=[
    "13010202020102,22020001022302,12033303000333","13020202020202,12220201000223,01011333030300","12011313131313,23133323120112,23020003131323","02020200011223,13231201020202,03330302000333","12230202020212,01120200020223,01133303010333","02000202130202,13230202010201,01133303000333","13111323331302,23231302131313,23020003330300",
    "2414121434131201,1201122414141414,0300022444040300","3413010303030303,3413010303030303,2402000224440400","0224441414141414,0333231311133423,0224442402140400","2412244424022434,3303111334141414,0400041414440400","1301133424241414,2413122444140214,3423020004340400","0300030203022424,3413010202020303,1404442402000444","1201122433131313,1433131311133303,2302000224040444","2302000324131303,2413340302020202,0201144404010444",
    "130113331311142323,243403130212020203,022444240200022444","231334131113233303,230200021212231224,221201122324232444","020113133414241413,241444341313010313,240200022444240200","233414443434240201,033333131113341414,240200044414040300","231223020002222402,141412111333130102,230444040002030444","241224443413231201,331313011334141314,240300044424120400","133413111333131301,231412132444342402,331304030004440400","241333131113331301,120102232323232324,240202000224242444",
    "151215552525351301,353545141114442402,350300032555050500","452422244424020303,351311144414140204,350300031335550500","352525222444240203,030401144414111335,131225553503000555","020444040400022445,030301133313111335,250225550500040555","155525252224442403,041224144414111435,350300033555350300","022444141114451515,253513111333130102,122402000225550500","352335553503030303,030402244424222445,350311055515110555","133555351313131301,030401144414111435,354524120300022555"];
  const read=text=>{
    const keys=text.split(",").map(k=>({lo:[...k].filter((_,i)=>i%2===0).map(Number),hi:[...k].filter((_,i)=>i%2).map(Number)}));
    return {stops:keys[0].lo.length,levels:1+Math.max(...keys.flatMap(k=>k.hi)),keys};
  };
  function recut(stops,levels,aim,seed,tries=160) {
    const rand=random(seed),set=bases.map(read).filter(q=>q.stops===stops && q.levels===levels).map(layout=>({layout,slides:solve(layout,{lean:true,path:false}).slides})).filter(q=>q.slides>=aim);
    if (!set.length) return null;
    let {layout:now,slides}=set[rand(set.length)];
    // The other two keys may trade places, and the bunch may turn over.
    const swap=rand(2)===1,over=rand(2)===1,turn=k=>over?{lo:k.hi.map(h=>levels-1-h),hi:k.lo.map(l=>levels-1-l)}:k;
    const other={stops,levels,keys:(swap?[1,0,2]:[0,1,2]).map(i=>turn(now.keys[i]))},found=solve(other,{lean:true,path:false}).slides;
    if (found>=aim && Number.isFinite(found) && open(other)) { now=other; slides=found; }
    for (let n=0;n<tries;n++) {
      const next={stops,levels,keys:now.keys.map(k=>({lo:k.lo.slice(),hi:k.hi.slice()}))},k=next.keys[rand(3)],x=rand(stops),p=rand(levels),q=rand(levels);
      k.lo[x]=Math.min(p,q); k.hi[x]=Math.max(p,q);
      if (!smooth(k)) continue;
      const r=solve(next,{lean:true,path:false}); if (!r || !Number.isFinite(r.slides) || r.slides<aim || !open(next)) continue;
      now=next; slides=r.slides;
    }
    return {layout:now,slides};
  }
  const levels=[{stops:7,levels:4,minimum:9},{stops:8,levels:5,minimum:15},{stops:9,levels:5,minimum:22},{stops:9,levels:6,minimum:40}];

  // ---- key sets for the four levels ----------------------------------------
  // One letter per stop: six times the lowest plus the highest ring, in base 36.
  // All were recut like above. Then a search with the real outlines and a leaning
  // ring kept those that need every slide on a loose print (gap 0.55) and also
  // with 0.3 mm worn off every edge. Of those, these have the most wrong turns that
  // look right and show which key to move. Seed 42 is the first of each level. It
  // also holds when loose and worn at once.
  const sturdy=[
    "82322212018e8919l303l112039278ee2ef39l913l722e98e2f2712189l303leefl938ef99l91f203l308787819e2022f839l3029f2228ff978fl91932032eee81987ff99l30f22003l2888918111971879l303l9f287188203l3219l9f302732282f9lf818f2029f2219133989lf817f20373le8899179llf818f2019lf2203281820028f19l303l281839199lf918f203lf8200133f928888883l303l28103718ee9f2e119l31098ef2f879291188303l3082112f8f9lfff3f2019lf878fl32f29e8e8f203l3121128fe8flf8181302f9l27978889889l91ef2028fe9f9828228982833l303l877983789l9718f203ffe87189989e2278f8103l309l391332819ef8f203l9782f81118f99l91f22033lff8122891797888203l3089f838e1202ff219l3127201191289ef92819l310312110309e819ff119ll30f82819f879l991fe2028ff289e272203ee2e3l303l202378e8f8272719l30229f9718812202ff3l392102ff9ffe8f2ff27f3l303l918139l172002f19l979l812119ee20011983lf2208fe212298flf20303l330281732f9lfe872f2039l99fl9392827278ff20133l99l319f818ff98f20222f9129310fl91218f203l30720323f8f8228e19l9881203938299f811919l303lf282fef978fl91e3203fee20332191111812fl302f889818e291819273l303l8721897f9118f883l303l9f28f998ff911779l303l29ef279f979l388303l30f20218e281002f3l9303le9l9930818f9f8f202e239f9178f2798218e203l309101918118f82e13l303l18103f98ffe82f19l31338779331f8fl911f202f9188f891811299793l3303l77198f8182202f923ll30100003f792220273l303l21281977202fff13l913l9f928fl120012f19l927712019898fe882819lfe21e202f9791001972fl30282f28e81822202f819l330",
    "818gggmlg9ggfl91402gs4049379mffg8agsg8284044as40g8gsg2889379l9al403fas41e379la8fflasm92g404ssg302gsag8g93lf879mf44sge31081989fmfa9l979l3f203a4sama8gsa28919m9ef9gf204sa1218gaafm78afm981302gs430303882glm9787221m4sa204s818e89a8g9mamf81302gs440291202gf9m91829318gs4egs88f219lmfmfe2729asg204sg301212gfm9113fl9g4sg404s3038gmgem9112029f4s4204s818ffmmfge9fl991304gsg208e302g897al918294s41104s8199lg8fam9a79l3f2204mssg2011433a78fl919g202gsgem39fllmga78fl919g202f8gs19egassaasmm918f2402gs40302318gem9192e3fm4s4024s2gsg8a9g3l9979a82gsgf210g2033lf9987am917g202gmas303812gfm912f381g4s4004salf879l4818flm9ef28103ef218gam9ega9am971302gs410ml971279m9132289g202gsa8303022g8m912f2f2l4sa304s38fmg2f8ag8gsa19mf204s40g203mf2fa79gm918f202g4sa12f2033g9m91782812gs4002f313l97agmf8718ee4sg4204f204fg2fg9mf3ffg21as474s2gsa8gmf3ll979mm3gsg2430f3042fm4a799l919g202gmmsgff2ff9ma78fl917g202g84s189303g29m91399218gsg24se8302gefegm9e9814s44404s301132fgm9112712m4s4304s7ama198f2f20203g4s48104s23122a888gsg2e2fgm304m303819msamgassg22f4023gs40988gsa2g919ffmlmmf203g20fmf819lf3783l31a8gs429f8g9m98229f2033gm327as4031f9mf29f99203g99g21as404s188fmfm9asgaag228403gs408gsma1022918gla7gm304lf92gs42g9l3l3979mg8gsg914sg2001ag9a78fl918f202g9as989llg81731302g918as474s9919mamafagsgg81404mas402gsafglf3lf8799m2asg8a20837389fm8gsaa91agl303f4m82f919lmfmg8ef3fasg203gs8189mgm9f9afm971302gsm403139l914fmf2132f8gs491a82gsa9a9a3fl979mmf4sg9110ama89a1a82f202g21ass414sfmgg811183e379fmasg202ase379mfmfflasm929404ssg30g2002agga78fl911f202g9msg2033lfe987am918g202gaasg203932fa79gm917f202g4sa",
    "fmf2811022979l979m9fms4104s812fgffgeg9m979l91822f203asm9aegsmf2mf979l928924304s40gm3223ff8919l978am8gsg204msef2gllm9e819l97a792gsg202as812egmffeg9l979l91f2044g24s9amsmmf2129l979lglg204sgge321a8gf89f9m979l318f202gsg30918gmggmsmasm979f2g202gsg208f20198fm99lm9729f1as402fms3m39fglg918fl97af92gsg202gs8f2012efm789m913f32as402fgsf821022gegga79l37984s402gas2f20188gm79mm912281as4022gsff21022gegg879l31994s4021as2379l997a8gsa189a8efmfee8102979l97alfmf8222872gmsg2910ff31022gegga79l31894s402ggsf2028ffgsamm979ll3e8188gmgs123018gfma799l91822gs4a4430gfg2e89lg919l97af88gsg202gsf872018gmaa779l32244s402asg217278g81fal979l91g8103gsg4212f888g2g9l979l912f204e44s88f202eg8a9979l32094s4002as283202egma9879l97214s4029gsa9gegsmf2fm979lf2728a104s409fmsgsg273fl979masg204sm34gf20032g88f9m979fl3e818egsgg9l30182gla779l91212gs431130f212028g8maa79l918a4sa1a320f2017128g99m978fl3e818ggmmsl9719mf8ag8gsm9f21g304sg240272fgmgfg8fla79l91g22028fgs8f2018ffm79am918e22as402ggs8f20198fm79fm911021as402e4s8182g8fmfg9m979l39g2202glms2788fg2g2aml979l91g820474gs129l97aag88egsg8288404sae4028fl979lm8f8gsg20214044gsaef202233m4f9m979fl38178fglgs8130122gm9a79l91292gs402gf8f22202egfe8a79l973a4s4037942888fmfg2aml979l91g22018fms2f2102ggegga79l31994s402gas28f202egla9979l32014s4001asef2eflm9e919l97a792gsg202as8f20122fm78gm913f22as402fgs8f20122fm789m919132as402fgs812egmffeg9m979l91f204sg24118f202eg8a8979l32094s4001asff21022gemga79l31994s402gas8f20222gm789m913f32as402fgs88f202egfa9979l32394s4001asfmf2811022979l979m2f4sa104s812ffffgeg9m979l9182gf203asgm3283f28919l978am8gsg204msfm3823ff8919l978am8gsg204msfm3223ff8919l978am2gsg204ms21a8gf8ef9m979l318f202gsm3021a8ff89l9m979l318f202gsg30ef2gflm9e319l97a792gsg202as8f20122fm789m918f32as402fgsef2gflm91819l97a792gsg202as",
    "23202ehsth9m979l912hz505z50379l979n97bta7asg2493045z508e3l979nlfata8gsg2a3402hz50223l979nf8hsa7asg2ab302hz50mfnznm318sg2gsgegt5a15zb75zl47asa7an9nznm9719mtge302hzfmm979l912f202hfmt5gs505s50beaaeasg24039l979n2hzh205hz9nta7asg2f83l979mh4a502hz50eb8a7asg2993l979nlg8302hz50a41asa79nhshegsge34abzn305zn97asa87392gsgegtn55nzn305z2gsa7ataehn979l912a8202hz50bzhhegsa242egsa7ann303hzn308hta7asg22ffl979mhgn304bz50tnhegsg29g31asa79n5nhzn305z2gsa7attmgn979l913b8102hz50g214sa79nmnhegsg2f9lhzt405zehn979l918f202eegg5as504s502gsa7atmffn979l911ba402hz50l414sa79n9nzntmf81gtg2302hz2gsa7bm9919l979ngf5tzng205zn97asa312tgegsg82342033nz502gsa77ba9fn979l913hf202hz50bztgegsa1418asa7atn3045zn302f2022glghlf979l914hs504s502gsa7a8hmhn979l9728f202hz50hmgb7asg24013l97at2hzh205bzn97asg3af38gsgeggtm9nzn305zfnhegsg22a91asa79nabzzh205z873l979ng9mha7asg2ge302hz502gsa79ahthn979l9738h202hz502gsa7amhehn979l91983102hz50f2202fmhmgam979l9145t504s402f202hfhfghn979l3l2hs504t402gsa7a8hz19l979efn2hz58205zlfnznnm3m94egsgegtn975zb7bh4023l978hbl9a7asa22hzh402hz2gsa7bn9nhm979l9128h202hz50n97asgs4732gsgegthn9nzn305znfnzn9392942gsgegtn305zb75n813l979nlfataegsg2a5402hz50823l979ng9ana7asg2ge302hz50nfnznn382942gsgegtn305zb73n823l979nlfata8gsg2a5402hz50179l979n97bta7asg2483045z50223l979nfbhsa7asg25b302hz50813l979n9fata8gsg2a5402hz50813l979nlfata8gsg2as402hz50379l979n97bta7asg248304tz50mfnznm312sg2gsgegt5815zb75zmfnznm318sg2gsgegt5815zb7bzmfnznm378sg2gsgegt5815zb75z223l979nmbhsa7asg2ab302hz50tshegsg29g31asa79n5ehzn305zf2202hmhmghm979l9145t504s40f2202fehmgam979l9145t404s40tnhegsg29g81asa79n5ehzn305z2f2022glgalm979l914hs504s502f202hglghlm979l914hs504s5033202ehsthbm979l912hz505z502f202ehsnh9m979l912hz505z50279l979n97bta7asg2493045z50813l979nlfata8gsg2a5402hz50"
  ];
  function ready(stops,heights,aim,seed) {
    const text=sturdy[levels.findIndex(q=>q.stops===stops && q.levels===heights)]; if (!text) return null;
    const n=3*stops,count=text.length/n;
    for (let k=0;k<count;k++) {
      const at=(((seed-42+k)%count)+count)%count*n,keys=range(3).map(i=>{ const v=[...text.slice(at+i*stops,at+(i+1)*stops)].map(c=>parseInt(c,36)); return {lo:v.map(x=>Math.floor(x/6)),hi:v.map(x=>x%6)}; });
      const layout={stops,levels:heights,keys},{slides}=solve(layout,{lean:true,path:false}); if (slides>=aim) return {layout,slides};
    }
    return null;
  }

  // ---- rig ---------------------------------------------------------------
  function rigOf(layout,c) {
    const M=KeyBunchMesh,N=M.names,L=layout.stops,p=M.D.pitch,gone=-(L*p+75);
    const keyAt=x=>x>=L?false:{dx:-x*p},ringAt=h=>({Ring:M.ring(layout,h),Clip:M.ring(layout,h)});
    const first=[0,0,0],state={s:first,h:Math.round(heights(layout,first).reduce((a,b)=>a+b)/2)};
    const pose=({s,h})=>({...Object.fromEntries(s.map((x,i)=>[N[i],keyAt(x)])),...ringAt(h)});
    const near=(h,[a,b])=>Math.min(b,Math.max(a,h));
    // All stops key i can be pulled or pushed to in one go, with the ring hopping along.
    function runs(st,i,e) {
      const out=[]; let s=st.s,h=st.h; const path=[{}]; let run=false;
      for (;;) {
        const a=s[i],b=a+e; if (a>=L || b<0 || b>L) break;
        const r=pass(layout,s,i,a,b); if (r[0]>r[1]) break;
        const g=near(h,r); if (g!==h) { path.push(ringAt(g)); h=g; run=false; }
        if (run) path.pop(); path.push({[N[i]]:{dx:b===L?gone:-b*p}}); run=true;
        s=s.map((x,j)=>j===i?b:x);
        out.push({id:"ABC"[i]+(e>0?"+":"-")+Math.abs(b-st.s[i]),to:{s,h},path:b===L?[...path,{[N[i]]:false}]:path.slice(),
          say:b===L?"Pull the "+N[i].toLowerCase()+" right off.":(e>0?"Pull the ":"Push the ")+N[i].toLowerCase()+(e>0?" out ":" in ")+(Math.abs(b-st.s[i])===1?"one tooth.":Math.abs(b-st.s[i])+" teeth.")});
      }
      return out;
    }
    const won=st=>st.s[GOLD]===L,ids=[0,1,2];
    const moves=st=>won(st)?[]:ids.flatMap(i=>[...runs(st,i,1),...runs(st,i,-1)]);
    function blocked(st) {
      if (won(st)) return [];
      const out=[],{s}=st,[lo,hi]=heights(layout,s),push=(id,...path)=>out.push({id,path});
      const no=(i,e,t=s)=>{ const b=t[i]+e; if (b<0) return true; const r=pass(layout,t,i,t[i],b); return r[0]>r[1]; };
      for (let h=lo;h<=hi;h++) for (const i of ids) for (const e of [1,-1]) {
        // One key too far, at every height the ring has here.
        if (no(i,e)) push("ABC"[i]+(e>0?"+":"-")+" ring at "+h,{},ringAt(h),{[N[i]]:{dx:-(s[i]+e)*p}});
        // Two keys as one.
        for (const j of ids) if (j>i && no(i,e) && no(j,e)) push("ABC"[i]+"ABC"[j]+(e>0?"+":"-")+" together, ring at "+h,{},ringAt(h),{[N[i]]:{dx:-(s[i]+e)*p},[N[j]]:{dx:-(s[j]+e)*p}});
      }
      // The ring one tooth too high or too low.
      if (lo>0) push("ring to "+(lo-1),{},ringAt(lo-1));
      if (hi<layout.levels-1) push("ring to "+(hi+1),{},ringAt(hi+1));
      // Lift, tip or twist a key out of the bunch.
      for (const i of ids) {
        const X=-s[i]*p;
        for (const d of [1,-1]) {
          push(N[i]+(d>0?" up":" down"),{},{[N[i]]:{dx:X,dz:60*d}}); push(N[i]+(d>0?" to the left":" to the right"),{},{[N[i]]:{dx:X,dy:60*d}});
          push(N[i]+" swung "+d,{},{[N[i]]:{dx:X,rotate:.35*d,pivot:[0,0,0]}}); push(N[i]+" tipped "+d,{},{[N[i]]:{dx:X,rotate:.35*d,axis:[0,1,0],pivot:[0,0,M.layer(i)+3]}});
          push(N[i]+" rolled "+d,{},{[N[i]]:{dx:X,rotate:.35*d,axis:[1,0,0],pivot:[0,0,M.layer(i)+3]}});
        }
      }
      // Stop a key half way, then try another one.
      for (const i of ids) for (const e of [1,-1]) if (!no(i,e) && s[i]+e<L) {
        const t=s.map((x,j)=>j===i?x+e:x),r=pass(layout,s,i,s[i],s[i]+e);
        for (const j of ids) for (const f of [1,-1]) if (j!==i && no(j,f) && no(j,f,t)) {
          const h=near(st.h,r),[a,b]=meet(r,needs(layout,j,s[j]),needs(layout,j,s[j]+f)); if (a<=b) continue;
          push("ABC"[i]+" half way, then "+"ABC"[j]+(f>0?"+":"-"),{...ringAt(h),[N[i]]:{dx:-(s[i]+e/2)*p}},{[N[j]]:{dx:-(s[j]+f)*p}});
        }
      }
      return out;
    }
    return {start:state,pose,moves,blocked,won};
  }
  // The ring hops to `h` on the way, so the rig's states carry it along.
  function solutionIds(layout,rig,route) {
    let st=rig.start; const ids=[];
    for (const p of route.slice(1)) { const m=rig.moves(st).find(m=>m.to.s.join()===p.join()); if (!m) throw Error("The route and the rig disagree"); ids.push(m.id); st=m.to; }
    return {ids,end:st};
  }

  engines.keybunch={
    title:"Key Bunch",
    subtitle:"Free the gold key",
    fields:[["stops","Teeth on each key",6,10],["levels","Heights of the ring",3,6],["minimum","Fewest slides to ask for",4,60]],
    printFields:[["clearance","Gap per side (mm)",.15,.6,.05]],
    defaults:level=>({...levels[level],clearance:.35}),
    build(p,level,seed) {
      const {layout,slides:tipped}=ready(p.stops,p.levels,p.minimum,seed)||recut(p.stops,p.levels,p.minimum,seed)||carve(p.stops,p.levels,p.minimum,seed);
      if (tipped<p.minimum) throw Error("The longest way out found with these keys takes "+tipped+" slides. Ask for fewer slides, more teeth or more ring heights.");
      const best=solve(layout),M=KeyBunchMesh;
      const parts=M.parts(layout,p.clearance),rig=rigOf(layout,p.clearance),{ids,end}=solutionIds(layout,rig,best.route),about=survey(layout);
      const names=M.names,build=PuzzleRig.posed;
      rig.solution=ids;
      rig.press={"Ring|Clip":.3};
      // Fingers hold a key at the middle of its bow, and the ring by both ears at once.
      const ear=M.open(layout.levels,p.clearance).y/2+M.D.wall+M.D.ear.out/2,ears=[[[-ear,0,M.D.throat/2],[ear,0,M.D.throat/2]]];
      rig.grip=Object.fromEntries(M.bows.map(({at:[x,y]},i)=>[names[i],[[x-M.D.pitch/2,y,M.layer(i)+M.D.thick/2]]])); rig.grip.Ring=rig.grip.Clip=ears;
      rig.built=()=>{ const q=rig.pose(rig.start); return parts.map(x=>build(x,q[x.name])); };
      // For the picture the whole scene is shifted, so that the other two keys lie where they lay.
      const last=rig.pose(end),back=Math.min(end.s[0],end.s[1])*M.D.pitch,put=q=>({...q,dx:(q.dx||0)+back});
      rig.show={start:rig.pose(rig.start),win:{...Object.fromEntries(names.filter(n=>last[n]).map(n=>[n,put(last[n])])),[names[GOLD]]:{dx:4,dy:-66,dz:-M.layer(GOLD)}}};
      const startText="All three keys are home. The ring sits at their shoulders and the gold star sticks out the furthest.",winText="The gold key is in your hand.";
      return {layout,parts,rig,slides:best.slides,tipped,places:about.places,ways:about.ways,
        walkthrough:PuzzleRig.walkthrough(parts,rig,{start:startText,end:winText}),path:best.route,
        startText,winText,setupText:"Slide the three keys together with the bows at one end. Press the two halves of the ring together round the shoulders.",
        metric:[best.slides,"slides"],secondary:[about.places,"places to be"],
        difficulty:{metric:"slides",value:best.slides,unit:"slides"},
        difficultyNote:"One slide moves one key one way, any distance. With the ring tipped as far as it goes, the shortest way takes "+tipped+" slides.",
        rules:"Get the gold key off the ring. The keys never move the ring. Hold it by both ears, lift or lower it to let a tooth through, and slide one key at a time. The other two keys end in a tooth too tall for the ring, so they stay on.",
        print:"Five flat parts, no supports. Print the star in gold, the clover in red, the square in blue and the ring in pale grey. Keys print with the side that has a groove down. The two halves of the ring print lying down. Before you play, scrape off the first-layer lip and run each key back and forth twenty times. Rub in candle wax if one still drags.",
        solution:ids.join(" "),reusable:false};
    },
    page:{
      note:"Three keys ride on each other in one tight ring. Only the gold key can leave. A new seed cuts new teeth.",
      steps:()=>["Get the gold key off the ring. Its star is your handle.","Slide the keys one at a time. They never move the ring. You do: hold it by both ears and lift or lower it to let a tooth through.",
        "A tooth that points up needs the ring high. A tooth that points down needs it low. It cannot be both.","The other two keys end in a tooth too tall for the ring, so they stay on. To start again, push the gold key back in and mix them."],
      info:r=>r.slides+" slides · 3 keys",
      kit:()=>"A new seed needs three new keys. The ring stays."
    }
  };
  globalThis.KeyBunch={solve,survey,heights,pass,steps,carve,recut,ready,read,bases,levels,sturdy,rigOf,needs,gold:GOLD};
})();
