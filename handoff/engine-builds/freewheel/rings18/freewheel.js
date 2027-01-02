// Freewheel: two crossing rings of ten pegs. The pointed doorway lets only stars
// pass on ring A, the round one only balls on ring B. Sort them and both rings run free.
(() => {
  "use strict";
  const {engines,random}=PuzzleLab,N=10,C=3,kinds="pbm";
  const range=n=>Array.from({length:n},(_,i)=>i),mod=(a,n)=>((a%n)+n)%n;
  // 18 places. Ring A holds places 0 to 9. Ring B shares places 0 and 3, its others are 10 to 17.
  // Both lists run from crossing 0 at the front, along the island, to crossing 3 at the back.
  const ring={A:range(N),B:range(N).map(i=>i===0?0:i===C?C:i<C?N-1+i:N-2+i)};
  const barred={A:"m",B:"b"};
  const goal=range(18).map(i=>i===0||i===C?"p":i<N?"b":"m").join("");
  // Both doors stand at crossing 0, on the far side of it: between place 9 and place 0 of each ring.
  // One step of a whole ring: +1 carries place 9 through the door, -1 brings place 0 back.
  function step(cells,r,way) {
    const at=ring[r],door=cells[at[way>0?N-1:0]];
    if (door===barred[r]) return null;
    const out=[...cells]; at.forEach((c,i)=>{ out[at[mod(i+way,N)]]=cells[c]; });
    return out;
  }
  const spins=(cells,r)=>ring[r].every(c=>cells[c]!==barred[r]);
  const won=cells=>spins(cells,"A") && spins(cells,"B");
  const wrong=cells=>ring.A.filter(c=>cells[c]==="m").length+ring.B.filter(c=>cells[c]==="b").length;

  // ---- Start positions. Each entry: the 18 places, then the shortest way home, one letter per push.
  const read=text=>{ const [cells,way]=text.split(" "); return {cells,pushes:way.match(/[AB][+-]\d/g).map(q=>({ring:q[0],way:q[1]==="+"?1:-1,steps:+q[2]}))}; };
  // Made once by an exact search of all 1,969,110 arrangements, outward from home.
  const table=[
    ["pbbmmbbpbbmmbmmbmm B-4A-4B+7", "bbmbmmbmbbpmmmbmpb A-2B-6A-2B+8", "bbbbbmmbbmmmmmbpmp A-2B+3A-4B-9A+7",
     "mbbmbbmbbmpmmmbmpb B-6A-6B+8", "mbbmbpbbpbbmmmmbmm B-1A-3B-3A+8", "bmbpbbpmbbmmmbmmbm A-1B-3A-3B-2A+1",
     "bbpmbbmbbpmmmmbmmb A-3B-6A+4", "bbbbmbmmbmbpbpmmmm A-4B-1A-2B+9", "mmmpmmbbbbbbbbpmmm B-1A-1B-1A-1B+9",
     "pbbbbbmpbbmmmmbmmm A-6B-3A+9", "mpbmbmbbmbbmbmbmmp B-1A-5B-5A+7", "mbmbpmbmbbpmbmbbmm B-3A-2B-1A-2B+3",
     "pbbmbbmbbbmbmmmmmp A-3B+1A+3", "bbbbmmbmpbmbmbmmpm A-4B-2A-1B+7", "mbbmbbbpbbmmbmpmmm B+1A+3B-5A-3B+8",
     "bpbbbpbbmbmmmmbmmm A-8B-3A+3", "bmbbmbbmbbmpmmmbmp A-1B-7A-3B+8", "bbbmbpmbpmbmmmbmmb A-3B-1A-3B-5A+1",
     "pbbpmbbmbbbmbmmmmm A-4B-1A+4", "bbbmbbmbbmmbmpmmmp A-3B-2A-3B+3", "mbbbpbbbbpmmmmbmmm A+1B-3A+2B+3A+3",
     "mmbpmbbbbbmmbmpbmm B-4A-1B+1", "bbbpmbmmbbmbmbmpmm A-3B-2A-1B+5", "pbmbbmmpbmmmmbbmbb A-2B-5A-4B-1A+9",
     "mbbmbmbbmbpmbmmbpm B-4A-5B+6", "bbbpbmmbmbbmbmmmpm A-5B-1A+2B+3", "mbbmbbmbbpbpmmbmmm B-1A-3B-5A-3B+7",
     "pbmbbmbpbbmmbmmbmm A-2B-4A+5", "mbbmbbbbmbpmbmmmpm B+2A-8B-3A+8", "bpbbbmbbmbmmmbmmmp A-5B+1A-3B-3A+3",
     "mbmmbmbbbbpbmbmmpm B-2A-2B+4", "bbmbbmbbmbmpmmpmmb A-2B-9A-3B+3", "mbmpbbbbpbmmmmbmmb B-6A+5B+3A-7B+7",
     "bbpbbmbbpbmmmmbmmm A-5B-3A+3", "bmbmpbmbbbmbmbpmmm A-1B-2A-2B+9", "mmbbbbmbbpmpmmbmmb B-3A-1B-3A-5B+7",
     "pbbbmbbmbbmmmbmmpm A-4B-5A+7", "mmpbmpbbbbmmbmbbmm B-3A-1B-1A+9", "bpbbpmbmmbbmbmmbmm A-4B-1A-1B-6A+7",
     "bbbbpbmpbbmmmmbmmm A-6B-3A+2"],
    ["bpbbmmbpmbmbmmbmmb A-4B-2A-1B-4A+1B+3A+3", "bbmbbbmpbmmmbmmbpm B+2A-2B-2A-1B-1A-6B-3A+2", "mbbbbbbmbmmpmmpmbm B-2A-3B-1A-4B+4A+1B-6A-1B+9",
     "pbpmbbmbmmmmmbbmbb B-5A-6B-1A+1B+3A+3B+3", "mbmbbmmpmmmbbbmbbp B+1A-2B-4A-3B-1A-1B-1A+9", "bbmbpmmpbmbmbmbbmm A-2B-1A-2B-5A-2B+5A-1B-3A+1",
     "mpbmbmbbmbmbmbbpmm B-2A-5B+2A+4B-3A-4B+6", "bpmbmbmbmpbbbmmbmm A-1B-1A-1B-1A-3B-2A-1B+7", "pbmmmmbbbmbpbmbmmb B-1A-2B+1A-2B-3A-1B-3A-4B+7",
     "bpbmbpmbbbbmbmmmmm A-1B-1A+3B+1A-5B-1A+8", "mbmbbmmmbmbpbbbmmp B-1A-2B-2A-4B+4A-1B-3A+1", "mbmmbbbbpmbpbmmmbm B-1A-2B-1A-3B+1A+3B-4A-7B+7",
     "bmmbpbmbpmmmmbbmbb A-1B-3A-1B-2A-4B-1A+8", "bpmmmbbbbbmmmmbmpb A-2B-3A-1B+2A+2B-5A-2B+8", "mmbbmbbmbbmmmmpbpb B-3A-1B-4A-3B-2A-3B-3A-3B+7",
     "mmbmmbbpbpbbbbmmmm A+1B-1A-1B+1A-1B-2A+4", "mbmmmmbmbbpbmbmbbp B+1A-2B-6A-2B+4A-3B-3A+3", "bmbbbmmbmbmmppbmbm A-1B-3A-4B-2A-1B-3A-3B-3A+7",
     "bpbbmbbmmbpmmmmbbm A-4B-4A+3B-4A-7B-3A+7", "pmbpmmmbmbmbbbbbmm A-1B-2A-4B-2A+5B-2A-3B+2", "mbpmmbbbbmmbmbpmbm B-2A-4B-3A-2B+6A+4B-3A-4B+6",
     "mbmmpmbbbbmpbmmbbm B-4A-2B+2A-2B-3A+2B+3", "pbbmmbmpbbbmmbmmbm A-3B-1A+3B-3A-3B-1A-1B+7", "mmbmbpmbbpbmbmbmmb A+1B-1A+1B+1A-2B-1A-3B-5A+8",
     "mbbmbbmbpbmmmmmbbp B-2A+2B-3A-2B-2A-3B+8", "bbpmbmmbmmpbmmbbmb A-3B-2A-2B-2A+3B-2A-4B+5", "bmbbmmbbpbpmmbbmmm A-1B-5A+3B-1A-3B+1A-4B-3A+7",
     "mmpbbpbbbbmmmmbmbm B-3A+2B+3A+6B-8A-3B+8", "mbbbmmbbmpbmbmbpmm B-1A-4B-2A+5B-1A-6B+1A+3", "bbppmmbbbmmbmbbmmm A-2B-2A-1B+2A-1B-3A-2B+1A+3",
     "mbbmpmbbmbbmbmpbmm B-1A-5B-6A-3B-3A-3B+7", "bbmmbmmbbmbbbmppmm A-2B-1A-1B+4A-3B-2A+3B+3", "mbbbmbmbppmmmbmbmb A+2B-3A-2B-2A-1B-1A-2B-1A+7",
     "mmmbbmmbbbmmbpmbpb B-3A-1B-1A-1B-2A-1B+1", "pmpbmbbmbmbmmbmbbm A-1B-1A+1B-3A-4B-1A-5B+7", "mbmbmmbmpbmbpbbmbm B-2A+2B-1A-4B-1A-2B-1A+2B+3",
     "bmmbmmbppbbmbmbmmb A+3B-1A-4B+1A-1B-6A+4", "mmpbmpmbbmbbbmbmbm B-1A-1B-1A-3B-1A-2B-2A+4", "bmmbmmmbpbpbbbmbmm A+2B-2A-4B+1A-2B-3A-2B-3A+7",
     "pmbbmbbbbbmpmmmmmb B-3A+4B+3A-5B-6A-2B+7"],
    ["mbbbbmpbmbmbmmmpbm B-2A-3B-1A-2B-2A-1B-3A-3B-3A-3B+7", "bpmmbmpbmmbmbbbbmm A-2B-1A-1B-4A-3B+1A-2B+4A+2B-3A-2B+6", "bmbmmmbbppbbbmmmmb A-1B-1A+2B-1A-3B-1A+1B+2A-1B-2A-1B-3A+5",
     "bmmmmbbbbmmpbbbmpm A-1B+2A-1B-3A-1B-3A+1B+2A+1B-2A-5B-2A-3B+7", "mmbpbpmbmbmbmbbmbm B-2A-1B-1A-5B+3A+5B-3A-4B-2A-1B+5", "mbppbbbmmbmmmmbbbm B-3A-7B-2A+5B-2A+1B+1A-3B+1A-1B-2A+4",
     "mbbbpmbmbmmbbpbmmm B-2A-4B-1A-1B+2A+2B-3A+1B+3A-4B-5A-3B+7", "mmmbbpbbmbmpmbmbbm B-3A-1B+1A-1B-4A+2B+1A-5B+5A+5B-3A-5B-4A+7", "mpbbbmmbmbbmmpmbmb B-1A-1B-2A-2B-1A+2B+3A-4B-8A-3B+7",
     "bbmbmmmmbbbpbmpbmm A-2B-1A-2B-4A+1B+3A-1B-5A-3B-3A-3B+7", "mbmbbbmmbmpbpmmbbm B-1A-1B+1A+1B-1A-1B-1A-1B-2A-2B-1A-2B+5", "mmmmmpbbmmbpbbbbmb B-1A-1B-1A-1B-3A-3B-1A-1B+6A+5B-3A-5B-4A+7",
     "mbbbmmbppbbmmbmmbm B-1A-1B+1A+4B-1A-1B+1A-2B-5A-5B+7", "mbbpbbpmbmbmmmmbbm B-1A-3B-2A-3B-1A-1B+3A+1B-3A-1B-4A+7", "bmbmbmbbpmmmbbbmpm A-1B+2A-2B-1A+2B-2A-2B+2A-2B-4A-1B+1A+3",
     "mbmbmpmmbmmbbbbmpb B-2A-2B-1A-2B-1A-2B-5A+3B+1A-3B-1A-1B-3A+7", "mbmbmmbbmmbpmbbmpb B-1A-2B-2A-1B-2A+2B+3A-5B-4A-2B+7", "pmbmmmbbmbbmpmbbbm B-1A-1B+1A-3B-1A+1B-2A-1B-1A-1B-4A+7",
     "pmbbpbmbmmmbmmbbmb A-1B-1A+1B-1A-1B-2A-2B+3A-3B-2A-2B-3A+5", "mmmbmbpmmbmbbbbbmp B-2A+1B+3A-2B-4A-6B+3A+1B-4A-1B+4A-1B-3A+1", "mbmmmmbmmbpbpmbbbb B-2A-2B+1A-1B-3A-1B-2A+2B-2A-3B+2",
     "mbppbmmmbbbmmmbbbm B-1A-2B-4A+1B+4A-1B-3A-1B-1A-1B+2A+3", "bbmmbmbmbmbmbpbmmp A-2B-1A-1B-3A-3B-2A+5B+1A+2B-1A-5B+1A+3", "mbmmpbbpmmbbmbmmbb B-1A-2B-1A-1B-2A-3B+1A+2B-2A-2B+2A-2B-3A+2",
     "mbbbmmbbmmpbbmbmpm B-2A-3B+4A-1B-3A-1B-2A+2B-2A-3B+2", "bmbmmmbbmbpmmmbpbb A-1B-6A-2B-2A-2B+2A+3B+3A+3B+3A+3B+3", "pmmbbbbbmmbmbmpmbm A-1B-1A-1B-1A+2B-1A-2B-1A-3B-1A-1B+3A+3",
     "mmbbbbbmmpmbmmbbpm B+2A+1B-3A-1B+3A-1B-3A-1B-1A-2B-1A-1B-1A+5", "bbmbpmmbmmbmbmpmbb A-2B-1A-4B-5A-2B+4A+2B-3A-2B-4A+7", "bmbbbmbpbmmpmmbmbm A-1B-3A-2B+1A-2B-1A-1B+1A+9B-3A-6B+3",
     "pbmmbmmmbbbmmbbbmp B-1A-2B-2A+2B+4A-2B-3A-1B+2A-4B-7A-3B+7", "mbmmmpbbmbbbpmbmmb B-1A-2B-1A-1B-3A+3B+1A-3B+2A-1B-3A-1B-1A+5", "mpbmbmbmpbmmbmbbbm B-4A-1B-2A-3B+2A-1B-4A-3B-3A-3B+7",
     "bbmmbbmmbmmbmppmbb A-2B-2A-1B-1A-4B+1A+2B-3A-1B-1A-1B+4", "mbmmmbbpmbbpmmmbbb B-1A-2B-1A-1B-2A-1B-1A-1B+5A+3B-9A-3B+2", "bbmpmmmmbbbbpmbmbm A-2B-1A-2B+2A+1B-7A+5B+4A+2B-3A+1B-1A-6B+4",
     "bbmbmmmpmmpbbbmmbb A-2B-1A-2B-1A+2B-2A-3B-1A-1B-4A+7", "mbbmmmmpbmmpbbmbbb B-4A-4B-1A-1B-3A+3B+1A-3B-1A-1B-1A+7", "bpmmmbbmbbmmmmbbbp A-2B-2A+2B+3A-2B-4A-2B+2A+3B-6A-3B-1A+7",
     "mpbmbmbpmmbbmmbbbm B-1A-3B-1A+2B-1A+1B+1A-1B-1A-4B-1A-1B-1A+9"],
    ["bmmmbmmmmbmbbbbppb A-1B-2A-1B-1A-1B-1A-4B+1A+1B-3A+1B+3A-2B+2A+2B-3A-2B+6", "bmmmbbbmbbbmppmmbm A-1B-1A-1B-2A-1B-1A-2B+4A+1B-5A-1B+5A-1B-3A+1B-4A-3B-3A+7", "mmmbbbppmbbbmbmmmb B-1A-1B-1A-1B-1A-1B-1A-2B+1A+4B+1A+3B-1A-2B+1A-3B-1A-2B-3A+8",
     "mmmbbbpmpmbbbbmmmb B-1A-1B-1A-1B-1A-3B-1A-1B+1A+4B+1A+3B-1A-7B-3A+5B+2A-3B-2A-4B+7", "bbmmmbbpmmbbbmmmpb A-2B-1A-1B-1A-1B-1A-2B-1A-1B-3A+6B+2A-5B+2A+2B-2A-2B-1A-1B-1A-1B+7", "mmmbbbmbbmbbmmmppb B-1A-1B-1A-1B-1A-1B-1A-1B-1A-1B-2A-3B+3A+1B-1A+1B-2A+2B+3A-4B-5A-3B+7",
     "mmbmmppbbmmbmbmbbb B-2A-1B-5A-2B+4A+1B+3A-1B-7A+2B+1A-5B+5A+5B-3A-5B-4A+7", "mmbbmbbpmbmbbmmpbm B-2A-1B-1A-2B-1A-1B-1A+3B+8A-3B-3A-3B+1A+1B-3A-1B-1A-1B+7", "mmmmmbpbbmbbmmbbpb B-1A-1B-1A-1B-3A-1B-1A+1B+7A-1B+1A-1B-1A+1B-2A-2B-3A-1B-2A+7",
     "bmmmbbbbpmmmmbmbpb A-1B-3A-1B-2A-1B-1A-1B-1A-3B+6A+2B-5A+2B+2A-2B-2A-1B-1A-1B-1A+7", "bmmmbbmpbmmbbmmbpb A-1B-2A-1B-1A-1B-1A-1B-1A-1B-3A+3B+1A-3B-1A-4B+5A+2B+2A-2B-5A+2B+3", "bmmmbbbppmbbmmbmmb A-1B-1A-1B-1A-1B-1A-1B-1A-1B-1A-2B-3A+3B+1A-1B+1A-2B+2A+3B-4A-5B-3A+7",
     "bmmbbmbbpmmmbmmbpb A-1B-3A-1B-1A-2B-3A-2B+1A+2B+3A+1B+2A+5B-2A-3B-1A-2B+6", "mbmbmpmbmmbbmbbpbm B-1A-2B-1A-1B-1A-1B-3A+4B+2A-5B+2A+2B-2A-2B-1A-1B-1A-1B+7", "mmbbbbmbpmmbbmmpmb B-2A-1B-1A-2B-1A-1B-1A-2B+1A+2B+1A+6B-1A-3B-1A-3B+2A-2B-3A+5",
     "bmmmbbppmbbmmbbmmb A-1B-1A-1B-2A-1B-1A-1B-1A-2B-3A+3B+1A-1B+1A-2B+2A+3B-4A-5B-3A+7", "mmmbpmbpbmbmbmmbbb B-1A-1B-2A-1B-1A-2B-3A-1B+5A+1B-5A-1B+2A+3B-4A-7B-3A+7", "mbmbmmpmmbbbmbmbpb B-1A-2B-1A-1B-1A-1B-4A+5B+2A-5B+2A+2B-2A-2B-1A-1B-1A-1B+7",
     "bmmmbmpmbmmbbbmpbb A-1B-2A-1B-1A-1B-1A-2B-3A+4B+1A-5B-1A+5B-1A-3B+1A-4B-3A-3B+7", "bmmmbpbmpmbbmmbbmb A-1B-1A-1B-1A-1B-1A-1B-2A-1B-1A+1B+6A+1B+2A-1B-2A-1B-3A-1B-1A+3", "bmmmbbpmmbbbbmmmpb A-1B-1A-1B-1A-1B-1A-2B-1A-1B-3A+6B+2A-5B+2A+2B-2A-2B-1A-1B-1A-1B+7",
     "bmmmbbbpbmbbmmpmmb A-1B-1A-1B-1A-1B-1A-1B-1A-1B-1A-2B+4A+1B-5A-1B+5A-1B-3A+1B-4A-3B-3A+7", "mbmbbmbmmmmbbbmppb B-2A-2B-1A-3B-1A-2B-2A+1B+2A+3B+1A+2B+5A-2B-3A-1B-2A+6", "mbbbmmmmpmbbbmmpbb B-1A-4B-1A-1B-1A-1B-4A+4B+2A-4B-2A+4B-2A+2B+2A-5B-2A-2B+7",
     "bmmmbbmpbmbmmbmpbb A-1B-1A-1B-2A-1B-1A-1B-1A-1B-3A+3B+1A-3B-1A-4B+4A+3B-5A-3B+8", "mmmbbpbbmbbbmmpmbm B-1A-1B-1A-1B-1A-1B-1A-1B-2A+4B+1A-5B-1A+5B-1A-3B+1A-4B-3A-3B+7", "mmmbbbmppmbbmbmbmb B-1A-1B-1A-1B-1A-1B-1A-2B-1A-3B+3A+1B-3A-1B-4A+5B+2A+2B-2A-5B+2A+3",
     "mmmbbbpbpmbbmmmbmb B-1A-1B-1A-1B-1A-1B-1A-1B-1A-1B-1A+1B+2A+1B+6A-1B-3A-1B-3A+2B-2A-3B+5", "mbmbmbmpbmmbbbmmpb B-2A-2B-1A-2B-1A-1B-1A-1B-1A+2B+2A+6B-2A-1B+2A-2B-2A+5", "bmmbbpmmmbbmbbmpmb A-1B-1A-1B-2A-3B-1A+1B+1A+6B-1A-3B-1A-3B-1A+2B+3A-4B-3A+7",
     "mmbbbbppmbbbmmmmbm B-1A-1B-1A-2B-1A-1B-1A-2B-3A+3B+1A-1B+1A-2B+2A+3B-4A-5B-3A+7", "bmmmbmbbbmbbmppbmm A-1B-1A-1B-1A-1B-1A-1B-2A-2B+5A+1B-3A-1B-4A+5B+2A+2B-2A-5B+2A+3", "bmmmmbbbbmbbmmmppb A-1B-1A-1B-1A-1B-2A-1B-1A-1B-2A-3B+3A+1B-1A+1B-2A+2B+3A-4B-5A-3B+7",
     "mmmbbbpbbmbbmmmpmb B-1A-1B-1A-1B-1A-1B-1A-1B-1A-1B-2A+4B+1A-5B-1A+5B-1A-3B+1A-4B-3A-3B+7", "mbbpmmbmbbbbmmpmbm B-1A-3B-1A-1B-1A+1B+1A+6B-1A-3B-1A-3B-1A+2B+3A-4B-3A+7", "bmmmmmbbmmbbmpbbpb A-1B-1A-1B-1A-1B-3A-1B-1A-2B+2A+1B-4A+3B+2A-3B-2A-1B-3A+7",
     "mmbbbbppmmbmmbmbmb B-1A-1B-2A-2B-1A-1B-1A-3B-3A+3B+1A-1B+1A-2B+2A+3B-4A-5B-3A+7", "mmmbbmbppmbmmbmbbb B-1A-1B-2A-1B-1A-1B-1A-1B-2A-2B+1A+2B+3A+1B+2A+5B-2A-3B-1A-2B+6"]];

  // Shortest way home by searching from both ends. Used for the near starts.
  function near(cells,limit=8) {
    const key=x=>x.join(""),walk=(from)=>{ const seen=new Map([[key(from),null]]); return {seen,front:[from]}; };
    const a=walk([...cells]),b=walk([...goal]);
    const grow=s=>{ const next=[]; for (const c of s.front) for (const r of "AB") for (const way of [1,-1]) { let x=c; for (let k=1;k<N;k++) { x=step(x,r,way); if (!x) break; const t=key(x); if (!s.seen.has(t)) { s.seen.set(t,{from:key(c),ring:r,way,steps:k}); next.push(x); } } } s.front=next; };
    for (let d=0;d<=limit;d++) {
      const small=a.front.length<b.front.length?a:b,hit=small.front.map(key).find(k=>a.seen.has(k)&&b.seen.has(k));
      if (hit) { const out=[]; for (let k=hit,e;(e=a.seen.get(k));k=e.from) out.unshift({ring:e.ring,way:e.way,steps:e.steps}); for (let k=hit,e;(e=b.seen.get(k));k=e.from) out.push({ring:e.ring,way:-e.way,steps:e.steps}); return out; }
      grow(small);
    }
    return null;
  }
  function pick(level,seed) {
    const list=table[level]; if (list?.length) return read(list[random(seed)(list.length)]);
    // Without the table: walk away from home at random.
    const rand=random(seed),want=[4,6,8,9][level]; let cells=[...goal];
    for (let i=0;i<want;i++) { const r="AB"[i%2],way=rand(2)?1:-1; let x=cells; for (let k=0,n=1+rand(6);k<n;k++) { const y=step(x,r,way)||step(x,r,-way); if (!y) break; x=y; } cells=x; }
    return {cells:cells.join(""),pushes:near(cells,40)};
  }

  const word={A:"yellow ring",B:"red ring"};
  function makeRig(layout,p) {
    const M=FreewheelMesh,g=M.loops(p.pitch),names=[],count={};
    const place=range(18).map(c=>c<N?g.A(c):g.B(ring.B.indexOf(c)));
    for (const k of layout.cells) { count[k]=(count[k]||0)+1; names.push({b:"Star",m:"Ball",p:"Pin"}[k]+" "+count[k]); }
    const kind=i=>layout.cells[i],cellsOf=s=>s.map(kind);           // state: which peg stands in each place
    const off=(i,[x,y])=>({dx:x-place[i][0],dy:y-place[i][1]});
    const pose=s=>Object.fromEntries(s.map((i,c)=>[names[i],off(i,place[c])]));
    const shift=(s,r,way)=>{ const at=ring[r],out=[...s]; at.forEach((c,i)=>{ out[at[mod(i+way,N)]]=s[c]; }); return out; };
    // One step of a ring in eight short shifts along the loop. On the tightest bend they cut the corner by 0.05 mm.
    const leg=(s,r,way,half=false)=>range(half?5:9).map(k=>Object.fromEntries(ring[r].map((c,i)=>[names[s[c]],off(s[c],g.track(r,i,way*k/8).at)])));
    // A push at the doorway in long legs, so that a stop is measured at its full depth, not at first touch.
    // The straight legs leave the loop by 0.6 mm at most. The tests measure the depth in the doorway itself.
    const push=(s,r,way)=>{ const i=way>0?N-1:0,c=ring[r][i]; return [0,.05,.5,1].map(t=>({[names[s[c]]]:off(s[c],g.track(r,i,way*t).at)})); };
    // All pegs of a kind are alike, and a peg meets only the fixed parts, its two neighbours and the pegs
    // at rest beside it. So outside a page every step of a peg, with the kinds of its neighbours, is swept
    // once in full. When the same step comes again the peg is lifted out for the sweep and put back at the end.
    const swept=typeof document==="undefined"?new Set():null;
    function once(s,r,way) {
      const path=leg(s,r,way);
      const at=ring[r],need=new Set(),near=i=>kind(s[at[mod(i,N)]]),rest="AB".replace(r,""),beside=[1,2,N-1,4].map(i=>kind(s[ring[rest][i]])).join("");
      at.forEach((c,i)=>{ const k=[r,way,i,near(i-1)+near(i)+near(i+1),i<5||i>N-3?beside:""].join(); if (!swept.has(k)) { swept.add(k); for (const j of [i-1,i,i+1]) need.add(names[s[at[mod(j,N)]]]); } });
      const skip=at.map(c=>names[s[c]]).filter(n=>!need.has(n)); if (!skip.length) return path;
      return [...path.map(w=>({...w,...Object.fromEntries(skip.map(n=>[n,false]))})),Object.fromEntries(skip.map(n=>[n,path[path.length-1][n]]))];
    }
    // The same step as plain shifts along the loop, for pictures and pages. It never counts as swept.
    const glide=(s,r,way,n=8)=>range(n+1).map(k=>Object.fromEntries(ring[r].map((c,i)=>[names[s[c]],off(s[c],g.track(r,i,way*k/n).at)])));
    const moves=s=>{ const out=[],cells=cellsOf(s);
      for (const r of "AB") for (const way of [1,-1]) if (step(cells,r,way)) { let kept; out.push({id:r+(way>0?"+":"-"),to:shift(s,r,way),get path() { return kept||=swept?once(s,r,way):glide(s,r,way); },glide:()=>glide(s,r,way),say:"Push the "+word[r]+" one peg on."}); }
      return out; };
    // Blocked tries keep only the pegs that matter on the board, so that it is the named plastic that stops them.
    const only=(path,keep)=>path.map((w,n)=>({...(n?{}:Object.fromEntries(names.filter(x=>!keep.has(x)).map(x=>[x,false]))),...Object.fromEntries(Object.entries(w).filter(([x])=>keep.has(x)))}));
    const blocked=s=>{ const out=[],cells=cellsOf(s);
      for (const r of "AB") for (const way of [1,-1]) {
        if (!step(cells,r,way)) out.push({id:r+(way>0?"+":"-")+" wrong peg at the door",path:only(push(s,r,way),new Set([names[s[ring[r][way>0?N-1:0]]]]))});
        else { // Stop half way, then try the other ring, both ways. The pegs beside each crossing decide it.
          const o=r==="A"?"B":"A",half=leg(s,r,way,true).pop();
          for (const turn of [1,-1]) if (step(cells,o,turn)) {
            const into=(turn>0?[N-1,C-1]:[1,C+1]).map(i=>names[s[ring[o][i]]]),beside=[N-1,0,1,C-1,C,C+1].map(i=>names[s[ring[r][i]]]),path=leg(s,o,turn);
            out.push({id:r+(way>0?"+":"-")+" half way, then "+o+(turn>0?"+":"-"),path:path.map((w,n)=>({...(n?{}:{...Object.fromEntries(names.map(x=>[x,false])),...Object.fromEntries(beside.map(x=>[x,half[x]]))}),...Object.fromEntries(into.map(x=>[x,w[x]]))}))});
          }
        }
      }
      // Pull pegs straight up: at a crossing, beside the island, on the outside, at a bend.
      for (const c of [0,C,1,5,7,10,15]) { const n=names[s[c]],at=pose(s)[n]; out.push({id:"lift "+n,path:[{},{[n]:{...at,dz:12}}]}); }
      return out; };
    // A peg comes out the way it goes in: lean it 9.5 degrees with its foot hooked under the sloped lip, then draw it off at 45 degrees.
    // The lip is on the outside of a loop, except along the island, where it is on the inside.
    // The two pegs on the crossings lift straight out.
    const z=M.sizes(p),tilts=range(18).map(c=>{ const r=c<N?"A":"B",i=ring[r].indexOf(c),t=g.track(r,i,0),e=.001,u=g.track(r,i,e).at,v=g.track(r,i,-e).at,L=Math.hypot(u[0]-v[0],u[1]-v[1]),along=[(u[0]-v[0])/L,(u[1]-v[1])/L];
      const middle=r==="A"?g.middle.A:g.middle.B,out=[along[1],-along[0]],far=(t.at[0]-middle[0])*out[0]+(t.at[1]-middle[1])*out[1]>0?1:-1,side=(i>0&&i<C)?-far:far,to=[out[0]*side,out[1]*side];
      return {axis:[-to[1],to[0],0],to,pivot:[t.at[0]+to[0]*z.foot,t.at[1]+to[1]*z.foot,z.floor+.9],rotate:9.5*Math.PI/180,pull:[-to[0],-to[1],1].map(x=>+x.toFixed(6))}; });
    const lean=name=>{ const c=names.indexOf(name),t=tilts[c]; return c===0||c===C||!t?null:{rotate:t.rotate,axis:t.axis,pivot:t.pivot}; };
    return {start:range(18),won:s=>won(cellsOf(s)),pose,moves,blocked,tilts,
      solution:layout.pushes.flatMap(q=>range(q.steps).map(()=>q.ring+(q.way>0?"+":"-"))),
      press:{"Tray|Star home":.2,"Tray|Ball home":.2,"Tray|Star tile":.2,"Tray|Ball tile":.2},
      show:{start:pose(range(18))},directions:["+z",...tilts.map(t=>t.pull)],
      twist:{"Star*":lean,"Ball*":lean,"Pin*":lean}};
  }
  const say=q=>"Push the "+word[q.ring]+((q.way>0)===(q.ring==="A")?" clockwise ":" counterclockwise ")+q.steps+(q.steps===1?" place.":" places.");

  engines.freewheel={
    title:"Freewheel",subtitle:"Make both rings spin",
    fields:[["minimum","Fewest pushes",1,23]],
    printFields:[["pitch","Peg spacing (mm)",22.6,24.6,1],["clearance","Gap per side (mm)",.2,.55,.05]],
    defaults:(level,size)=>({minimum:1,pitch:[22.6,23.6,24.6][size],clearance:.35}),
    build(p,level,seed) {
      const layout=pick(level,seed),M=FreewheelMesh,g=M.loops(p.pitch),{parts:fixed}=M.board(p);
      const place=c=>c<N?g.A(c):g.B(ring.B.indexOf(c)),parts=[...fixed,...M.pegs(p,[...layout.cells],place)];
      const rig=makeRig(layout,p),n=layout.pushes.length;
      const pushes={...rig,moves:s=>{ const q=layout.pushes[s.k]; let t=s.at; const path=[]; if (!q) return [];
        for (let i=0;i<q.steps;i++) { const m=rig.moves(t).find(m=>m.id===q.ring+(q.way>0?"+":"-")); path.push(...m.glide().slice(i?1:0)); t=m.to; }
        return [{id:"push "+(s.k+1),to:{k:s.k+1,at:t},path,say:say(q)}]; },start:{k:0,at:rig.start},pose:s=>rig.pose(s.at)};
      // The page replays a push from the walkthrough's own state, so the rig answers for both kinds of state.
      const one={moves:rig.moves,pose:rig.pose};
      rig.moves=s=>Array.isArray(s)?one.moves(s):pushes.moves(s); rig.pose=s=>one.pose(Array.isArray(s)?s:s.at);
      const walkthrough=PuzzleRig.walkthrough(parts,pushes,{route:range(n).map(k=>"push "+(k+1)),start:"Start here.",end:"Both rings run free."});
      let end=rig.start; for (const id of rig.solution) end=rig.moves(end).find(m=>m.id===id).to; rig.show.win=rig.pose(end);
      return {layout,parts,rig,walkthrough,path:layout.pushes,
        startText:"Eight yellow stars and eight red balls are mixed over two rings.",
        winText:"The stars are in the yellow ring, the balls in the red ring, and both spin all the way round.",
        setupText:"Pull both home plates up by their doorways, stand the pegs as in the picture, and press the plates back on.",
        metric:[n,"pushes"],secondary:[18,"pegs"],difficulty:{metric:"pushes",value:n,unit:"pushes"},
        difficultyNote:"The fewest pushes that bring this start home.",
        rules:"Push any peg and its whole ring slides. Only stars fit the pointed door, only balls fit the round door, and the grey pins pass both. A ring can only move while the other ring stands at a stop.",
        print:"All on one plate of 220 mm, no supports. Hook each foot under the sloped rim and stand the peg up. The two pegs on the crossings drop straight in. Press the two tiles onto the island: yellow towards the red plate, red towards the yellow plate, because the rings cross there. Then press both home plates down. Run each ring round twenty times before you play, and rub candle wax on the feet if it drags.",
        solution:layout.pushes.map((q,i)=>(i+1)+". "+say(q)).join(" "),reusable:true};
    },
    page:{
      note:"One print plays every start, and every mix can be solved. To mix, pull the two home plates off by their doorways and shuffle the pegs.",
      steps:r=>["Push any peg low down and its whole ring slides along.","Stars pass the pointed door, balls pass the round door, pins pass both.","The wrong peg stops at the door, right where the other ring can carry it away.","You win when both rings run all the way round."],
      info:r=>"18 pegs · "+r.metric[0]+" pushes",
      kit:r=>"Nothing. Every start uses the same print."
    }
  };
  globalThis.Freewheel={N,C,ring,goal,step,won,wrong,spins,read,near,table,pick,barred};
})();
