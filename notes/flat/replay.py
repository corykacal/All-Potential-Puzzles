# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import json,sys
log=r"<home>\.claude\projects\C--Users-Cory-Documents-AI-Projects-Puzzle-Model\03c96571-9328-42fb-ba44-efa6cdb64301\subagents\agent-a0ba894ad693b7777.jsonl"
want=["Prove in Lean that good arrangements fit","Split the cases by hand so that the arithmetic runs faster"]
found={}
for line in open(log,encoding='utf-8'):
    if not any(w in line for w in want): continue
    d=json.loads(line)
    c=d.get('message',{}).get('content')
    if not isinstance(c,list): continue
    for b in c:
        if b.get('type')=='tool_use' and b.get('input',{}).get('description') in want:
            found[b['input']['description']]=b['input']['command']
target=sys.argv[1].replace('\\','/')
for w in want:
    cmd=found[w]
    body=cmd.split("<<'EOF'\n",1)[1].split("\nEOF\n",1)[0]
    exec(body.replace("'proofs/FlatRules.lean'",repr(target)))
    print('replayed',w)
