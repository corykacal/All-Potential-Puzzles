export PATH=/opt/lean/lean-4.12.0-linux/bin:$PATH
cd /root/work/flexagon
(cat header.lean; grep -v '^import' F1.lean; cat part2.lean part3.lean part4.lean part5.lean part6.lean part7.lean $*; printf '\nend Flexagon\n\n'; for t in $(cat mains.txt); do echo "#print axioms Flexagon.$t"; done) > Flexagon.lean
python3 - <<'P'
for i,l in enumerate(open('Flexagon.lean',encoding='utf8'),1):
    if len(l.rstrip('\n'))>100 or 'sorry' in l: print(i,len(l),l.strip()[:80])
P
cat /root/work/lib/Motion.lean Flexagon.lean > /tmp/flexagon_x.lean && (time lean -j1 /tmp/flexagon_x.lean) 2>&1 | head -${HEAD:-40}
