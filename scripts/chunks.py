"""Reconstruct the 88 Lean product batches from the integer witnesses.
Run from the repository root. Only the Lean kernel certifies the resulting hints.
The optional CSV is a diagnostic, independent of the proof.
"""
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

# Integer upper approximations and traversal.
import math,functools
P=314159265358; Q=10**11; M=10**10; S=10**12
@functools.lru_cache(None)
def cosup(t):
    y=(P*t)**2; D=(Q*5000000)**2
    return max(0,sum((-1)**j*y**j*D**(6-j)*(math.factorial(12)//math.factorial(2*j)) for j in range(7)))*S//(math.factorial(12)*D**6)+1
@functools.lru_cache(None)
def expup(num,den):
    u=num*P**2; v=den*2*Q**2
    z=10**16*(v<<25)//((v<<25)+u)+1
    for i in range(25):z=z*z//10**16+1
    return z
def sharp(l,u,T,j):
    n=len(l)
    if j*(u+[T])[0]<=2500000:
        p=math.prod(cosup(j*a) for a in l)
        num=j*j*max(0,S-sum(x*x for x in l))
        den=25*S
    else:
        def gap(a,b):
            q=j*a//5000000
            return min(j*a%5000000,max(0,5000000*(q+1)-j*b))
        p=math.prod(cosup(gap(a,b)) for a,b in zip(l,u))
        num=max(0,min(j*S,5*10**18//T-j*S))**2*max(0,S-sum(x*x for x in u))
        den=25*S**3
    return p*expup(num,den)//(S**n*10**8)+1
def req(d):
    p=10**8-d
    a,b=0,4*M
    assert expup(b,M)//10**8+1<=p
    while b-a>1:
        r=(a+b)//2
        if expup(r,M)//10**8+1<=p:b=r
        else:a=r
    return b
w=iter(expand("witnesses"))
tree=iter(cert["tree"])
stats=collections.Counter()
cases=[]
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
    if sum(l[:2])>=1182000 or sum(l[:4])>=1842000 or sum(x*x for x in l)>10**12 or any(x>y for x,y in zip(l,u)):return
    n,v=next(w)
    ds=[]
    for j,c in enumerate(cert['weights'][n],1):
        d=v%100000001;v//=100000001
        p=sharp(l,u,t,j)
        if d==0:stats['zero']+=1
        elif p<=10**8-d:stats['sharp']+=1
        else:
            if j*(u+[t])[0]>=12500000: stats['bad']+=1
            stats['near']+=1
        ds.append((d,p))
    assert v == 0
    cases.append((l,u,t,n,ds))
scan([],[],800000)
assert len(cases)==3928 and not list(w) and not list(tree) and not stats["bad"]
print(stats)

# Per-frequency search. R uses 36 bits, six interval bounds use 8 bits each.
# Trials for small squared lengths use 20 bits per (h,k/2).
caps={(h,k):c*10000 for h,k,c,e in cert['scores']}
caps[0,2]=11820000000;caps[0,4]=18420000000;caps[2,2]=30240000000
for h in range(1,37): caps[h,0]=16000000000 if h==1 else 2*caps.get((0,h),0)
def packet(j,d,l,u,T):
    R=req(d)
    assert R<2**36
    assert j*(u+[T])[0]<12500000 and 25*R <= (60-j)**2*M
    hl=max([0]+[i+1 for i,a in enumerate(l) if j*a>=7500000])
    hu=36 if j*T>7500000 else sum(j*a>7500000 for a in u)
    ll=max([0]+[i+1 for i,a in enumerate(l) if j*a>=2500000])
    lu=144 if j*T>2500000 else sum(j*a>2500000 for a in u)
    def far(D):
        z=(j*j+25*D)*M-25*R
        return z>=0 and 100*j*j*D*M*M<=z*z
    dl=j*j//25
    while dl and not far(dl-1):dl-=1
    du=j*j//25
    while not far(du+1):du+=1
    hints=0
    n=len(l)
    count=0
    for h in range(max(hl,(dl-lu+2)//3),min(hu,du//4,(du-ll)//3)+1):
        for ki in range(max(0,(max(ll-h,dl-4*h)+1)//2),min(lu-h,du-4*h)//2+1):
            k=2*ki
            D=4*h+k
            count+=1
            lim=((j*j+25*D)*M-25*R)//(10*j)
            if 0<caps.get((h,k),0)<=lim:continue
            v=[2 if i<h else 1 if i<h+k else 0 for i in range(n)]
            H,K=max(0,h-n),max(0,h+k-max(n,h))
            if sum(a*x for a,x in zip(v,u))+(2*H+K)*T <=lim//10000:continue
            assert D<=24,(l,u,T,j,d,h,k,lim)
            left,right=0,1000001
            while right-left>1:
                t=(left+right)//2
                q=sum(max(x,min(y,t*a))**2 for x,y,a in zip(l,u,v))
                q+=H*min(2*t,T)**2+K*min(t,T)**2
                if q<=S:left=t
                else:right=t
            for t in [left,right]:
                if t<1:continue
                dist=sum(max(0,x-t*a,t*a-y)**2 for x,y,a in zip(l,u,v))
                dist+=H*max(0,2*t-T)**2+K*max(0,t-T)**2
                cap=(S+t*t*D-dist)*10000//(2*t)+1
                if cap<=lim:break
            else: raise RuntimeError((l,u,T,j,d,h,k,cap,lim))
            assert t < 2**20
            hints|=t<<(20*(13*h+ki))
    w=R|((hl|(hu<<8)|(ll<<16)|(lu<<24)|(dl<<32)|(du<<40)|(hints<<48))<<36)
    return w,count
def encode(case):
    l,u,T,n,ds=case
    ws=[];digits=[]; labels=0
    for j,(d,p) in enumerate(ds,1):
        if d and p>10**8-d:
            w,count=packet(j,d,l,u,T)
            labels+=count
        else:w=0
        ws.append(w);digits.append(d)
    v=sum(d*100000001**i for i,d in enumerate(digits))
    pack=lambda l: sum(a<<(20*i) for i,a in enumerate(l))
    return (pack(l),pack(u+[T]),len(l),n,v),ws,labels
def emit(data):
    p=',\n  '.join('⟨'+','.join(hex(x) for x in a)+'⟩' for a,w,z in data)
    t=',\n  '.join('['+','.join(hex(x) if x else '0' for x in w)+']' for a,w,z in data)
    return f'''module
public import Fourier.Phase3.Test
@[expose] public section
namespace Fourier.Batch
set_option maxRecDepth 4096
set_option maxHeartbeats 500000000
def inputs : List Item := [
  {p}]
def hints : List (List Nat) := [
  {t}]
theorem verified : batch inputs hints = true := by decide +kernel
end Fourier.Batch
'''

def gen(arr):
 out=Path('Fourier/Phase3/Chunks')
 out.mkdir(exist_ok=True)
 names=[]
 # Early leaves require many more nearest-label tests.
 cuts = list(range(0,384,16)) + list(range(384,896,32)) + list(range(896,len(arr),64)) + [len(arr)]
 batch_index=[]
 for number,(i,stop) in enumerate(zip(cuts,cuts[1:])):
    data=arr[i:stop]
    batch_index.extend([number]*len(data))
    suffix=f'{number:03d}'
    body=emit(data).replace('inputs','inputs'+suffix).replace('hints','hints'+suffix).replace('verified','verified'+suffix)
    (out/f'Chunk{suffix}.lean').write_text(body)
    names.append(suffix)
 head='module\n'+''.join(f'public import Fourier.Phase3.Chunks.Chunk{x}\n' for x in names)+'''
@[expose] public section
namespace Fourier.Batch
'''
 def balanced(vals):
    if len(vals)==1:return vals[0]
    m=len(vals)//2
    return '('+balanced(vals[:m])+' ++\n    '+balanced(vals[m:])+')'
 head+='def items :=\n  '+balanced(['inputs'+x for x in names])+'\n\nend Fourier.Batch\n'
 Path('Fourier/Phase3/Chunks.lean').write_text(head)
 print('chunks',len(names))
 assert len(names)==88
 return batch_index

arr=[encode(case) for case in cases]
batch_index=gen(arr)

# Report the two levels of branching separately.
stats=collections.Counter()
report=[]
fail=[]
for idx,((l,u,T,n,ds),(p,w,z)) in enumerate(zip(cases,arr)):
 before=stats.copy()
 for j,word in enumerate(w,1):
    if word==0:continue
    R=word%(1<<36); hints=word>>84
    hl,hu,ll,lu,dl,du=[(word>>(36+8*k))%256 for k in range(6)]
    for h in range(max(hl,(max(0,dl-lu)+2)//3),min(hu,du//4,max(0,du-ll)//3)+1):
      for ki in range(max(0,(max(ll-h,dl-4*h)+1)//2),max(0,min(lu-h,du-4*h))//2+1):
        k=ki*2; D=4*h+k
        lim=((j*j+25*D)*M-25*R)//(10*j)
        if 0<caps.get((h,k),0)<=lim:stats['table']+=1;continue
        v=[2 if i<h else 1 if i<h+k else 0 for i in range(len(l))]
        H,K=max(0,h-len(l)),max(0,h+k-max(len(l),h))
        t=hints>>(20*(13*h+ki))&1048575
        if t:
            dist=sum(max(0,x-t*a,t*a-y)**2 for x,y,a in zip(l,u,v))
            dist+=H*max(0,2*t-T)**2+K*max(0,t-T)**2
            cap=max(0,S+t*t*D-dist)*10000//(2*t)+1
            stats['trial']+=1
        else:
            cap=(sum(a*x for a,x in zip(v,u))+(2*H+K)*T)*10000
            stats['endpoints']+=1
        if cap>lim:fail.append((idx,j,h,k,t))
 delta=stats-before
 small=sum(1 for i,word in enumerate(w,1) if not word and ds[i-1][0] and i*(u+[T])[0]<=2500000)
 box=sum(1 for i,word in enumerate(w,1) if not word and ds[i-1][0] and i*(u+[T])[0]>2500000)
 zeros=sum(d==0 for d,_ in ds)
 near=sum(bool(word) for word in w)
 assert small+box+near+zeros==len(ds) and sum(delta.values())==z
 report.append([idx+1,batch_index[idx],n,len(ds),zeros,small,box,near,delta['table'],delta['endpoints'],delta['trial']])
assert not fail,fail[:12]
print('label tests',stats, 'total', sum(stats.values()))
print('zero / small / general box / nearest',*[sum(r[i] for r in report) for i in range(4,8)])
Path('logs').mkdir(exist_ok=True)
with Path('logs/products.csv').open('w',newline='') as f:
 writer=csv.writer(f)
 writer.writerow(['product_1based','chunk_0based','row_0based','degree','zero','small','box','near','label_table','label_endpoints','label_trial'])
 writer.writerows(report)
