import subprocess,os,itertools,re
out=[]
ty={"T":"01","L":"10","B":"11","P":"00"}
for rg in ["10101","01110","11011","11101","01010","01011","11111"]:
  for ca in ["TLLT","TLLP","TLBT","TBLT"]:
    for do in ["TLLT","TLLP","TLBT","TBLT","PLLT"]:
      l=lambda s:"".join(ty[x][0] for x in s); h=lambda s:"".join(ty[x][1] for x in s)
      r=subprocess.run(["./t2","5","11111","11111",l(ca),h(ca),l(do),h(do),"1","99999","aBcD./AbCd.",".aBcD/.AbCd","AbCd./aBcD.",".AbCd/.aBcD","abCD./ABcd.","ABcd./abCD."],capture_output=True,text=True,env={**os.environ,"RG":rg}).stdout
      v=re.findall(r"(-?\d+) blocked, (-?\d+) free",r); lg=re.findall(r"legal (\d+) reached (\d+)",r)[0]
      out.append((rg,ca,do,lg,v)); 
for o in out: print(o[0],o[1],o[2],"reach %.2f"%(int(o[3][1])/int(o[3][0])),"alt"," ".join("%s/%s"%x for x in o[4][:4]),"half"," ".join("%s/%s"%x for x in o[4][4:]))
