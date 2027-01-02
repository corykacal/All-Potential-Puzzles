import re,sys
head=open('header.txt').read() if len(sys.argv)<3 else ''
out=[head+"\nnamespace NobodyChooses\nopen Motion\n\nvariable {P : Type}\n"]
for f in sys.argv[1].split(','):
    s=open(f).read()
    s=s.split("variable {P : Type}\n",1)[1].rsplit("end NobodyChooses",1)[0]
    out.append(s.rstrip()+"\n")
out.append("\nend NobodyChooses\n")
sys.stdout.write("".join(out))
