#!/bin/bash
# usage: leancheck.sh FILE.lean [DEP1.lean DEP2.lean ...]
# Joins dependencies (in order) before FILE, appends #print axioms for every theorem in FILE, checks with Lean 4.12.
LEAN=/opt/lean/lean-4.12.0-linux/bin/lean
F=$1; for g in "$@"; do [ -f "$g" ] || { echo "no such file: $g"; exit 2; }; done; shift
T=$(mktemp -d); : > $T/all.lean
python3 - "$F" "$@" > $T/all.lean <<'P'
import sys,re
f,*deps=sys.argv[1:]
out=[]
for d in deps+[f]:
    s=open(d,encoding='utf-8').read().replace('\r\n','\n')
    out.append(re.sub(r'^(import [^\n]*|prelude)\n','',s,flags=re.M))
src='\n'.join(out)
body=out[-1]; ns=[]; names=[]
for line in body.split('\n'):
    m=re.match(r'\s*namespace\s+(\S+)',line)
    if m: ns.append(m[1]); continue
    m=re.match(r'\s*end\s+(\S+)',line)
    if m and ns and ns[-1]==m[1]: ns.pop(); continue
    m=re.match(r'\s*(?:@\[[^\]]*\]\s*)?(?:protected\s+|private\s+)?(?:theorem|lemma)\s+([^\s:({\[]+)',line)
    if m and 'private' not in line.split('theorem')[0]: names.append('.'.join(ns+[m[1]]))
print(src); print()
for n in names: print('#print axioms',n)
P
nice -n 5 $LEAN -j1 $T/all.lean > $T/out 2>&1; rc=$?
grep -v "does not depend on any axioms\|depends on axioms: \[\(propext\|Classical.choice\|Quot.sound\|, \)*\]" $T/out | head -${LINES_MAX:-60}
echo "exit $rc; theorems audited: $(grep -c "axioms" $T/out); nonstandard: $(grep 'depends on axioms' $T/out | grep -c 'sorryAx\|ofReduceBool\|trustCompiler')"
rm -rf $T; exit $rc
