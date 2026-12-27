"""Integer diagnostic for the initial box test. No proof relies on this report."""
from pathlib import Path
import csv, re, json, collections
source = Path("Fourier/Phase3/Witnesses.lean").read_text()
cert = json.loads(Path("data/fourier_certificate.json").read_bytes())
defs = dict(re.findall(r"^def (rows\d+|witnesses) : Table := (.*?)(?=^def |^theorem )",source,re.M|re.S))
def expand(key):
    for name,num,x in re.findall(r"(rows\d+)|\.useRow (\d+) (\d+)",defs[key]):
        if name:
            yield from expand(name)
        else:
            yield int(num),int(x)
def box_digit(l,u,t,j):
    def gap(a,b):
        q=j*a//5000000
        return min(j*a%5000000,max(0,5000000*(q+1)-j*b))
    mass=max(0,10**12-sum(x*x for x in u))
    slope=min(j*10**6,max(0,5000000000000//t-j*10**6))
    energy=sum(gap(a,b)**2 for a,b in zip(l,u))*10**12+slope*slope*mass
    num=3141592**2*energy
    den=2*10**12*5000000**2*10**12
    q=10**16*(den*2**18)//(den*2**18+num)+1
    for _ in range(18):
        q=q*q//10**16+1
    return max(0,10**8-(q*10**8//10**16+1))
w=iter(expand("witnesses"))
tree=iter(cert["tree"])
stats=collections.Counter()
records=[]
def scan(l,u,t):
    item=next(tree)
    if item is not None:
        i,b=item
        if i<0:
            scan(l,u,b)
            scan(l+[b],u+[t],t)
        else:
            scan(l,u[:i]+[min(x,b) for x in u[i:]],min(b,t))
            scan([max(x,b) for x in l[:i+1]]+l[i+1:],u,t)
        return
    reason=next((s for s,e in [
      ("pair",sum(l[:2])>=1182000),("quad",sum(l[:4])>=1842000),
      ("energy",sum(x*x for x in l)>10**12),("empty",any(a>b for a,b in zip(l,u)))] if e),"products")
    stats[reason]+=1
    fields=[len(records)+1,reason,len(l)]
    if reason=="products":
        n,v=next(w)
        cs=cert['weights'][n]
        score=0
        need=[]
        for j,c in enumerate(cs,1):
            v,d=divmod(v,100000001)
            score+=c*d
            if d>box_digit(l,u,t,j):
                need.append(j)
        assert v==0 and score>=79404160000000000
        stats['terms']+=len(cs)
        stats['covered_by_box']+=len(cs)-len(need)
        stats['above_box']+=len(need)
        fields+=[n,len(cs),score-79404160000000000,len(cs)-len(need),len(need),' '.join(map(str,need))]
    else:
        fields+=['']*6
    records.append(fields)
scan([],[],800000)
assert not list(w) and not list(tree) and len(records)==4185 and stats['terms']==119624
with Path('logs/leaf-diagnostics.csv').open('w',newline='') as f:
    out=csv.writer(f)
    out.writerow(['leaf_preorder_1based','class','explicit_coordinates','row_0based','degree',
                  'integer_excess','box_sufficient','above_box','above_box_frequencies'])
    out.writerows(records)
print('Python diagnostic. Baseline before the stronger estimates in Phase3/Sharp and Phase3/Sound.')
for k,v in stats.items():
    print(k,v)
