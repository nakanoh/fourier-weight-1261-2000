"""Untrusted witness search, not used by Lake. Standard Python only.
Digits propose lower bounds on 1-P. Their sum is certified in Lean.
The real-to-digit inequalities are certified separately in Phase3/Sound and Phase3/Complete.
"""
from pathlib import Path
from math import pi, exp, cos, sqrt, floor, ceil, prod
import json

cert = json.loads(Path('data/fourier_certificate.json').read_bytes())
C = {(h, k): c/10**6 for h,k,c,e in cert['scores']}
C[0,2], C[0,4] = 1.182, 1.842
C[2,2] = C[0,2] + C[0,4]
for h in range(1,37):
    C[h,0] = 2*C.get((0,h), 0.8 if h == 1 else sqrt(h))
weights = cert['weights']
gauss = pi*pi/2
hist = [0]*7
margins = []
def propose(l, u, T):
    # Fixed-point input endpoints. All uses of floating point here are heuristic.
    top = u[0] if u else T
    freqs = list(range(1,61))
    z = [j/5 for j in freqs]
    m = [(12-x)**2 for x in z]
    for j in range(60):
        if not l or (j+1)*l[0] <= 2500000:
            m[j] = min(m[j], z[j]**2)
    L, U = [v/1e6 for v in l], [v/1e6 for v in u]
    tail = T/1e6
    n = len(l)
    fmax = min(60, (12500000-1)//top)
    for h in range(37):
        if h and fmax*(u[h-1] if h<=n else T) < 7500000:
            break
        for k in range(0,145-4*h,2):
            d = 4*h+k
            if not d: continue
            first = (2500000-1)//(u[h+k-1] if h+k<=n else T)+1
            if h: first = max(first, (7500000-1)//(u[h-1] if h<=n else T)+1)
            last = fmax
            if h<n: last = min(last, 7500000//l[h])
            if h+k<n: last = min(last, 2500000//l[h+k])
            if last < first: continue
            if sqrt(d) > last/5 + 2: continue  # deliberately loose initial cap, below
            v = [2 if i<h else 1 if i<h+k else 0 for i in range(n)]
            H, K = max(0,h-n), max(0,h+k-max(n,h))
            cap = min(sqrt(d), C.get((h,k),sqrt(d)),
                      sum(x*y for x,y in zip(U,v)) + (2*H+K)*tail)
            if d<=24:
                left,right = 0.,1.
                for _ in range(15):
                    t = (left+right)/2
                    q = sum(max(x,min(y,t*a))**2 for x,y,a in zip(L,U,v))
                    q += H*min(2*t,tail)**2+K*min(t,tail)**2
                    if q<=1: left=t
                    else: right=t
                dist = sum(max(0,x-t*a,t*a-y)**2 for x,y,a in zip(L,U,v))
                dist += H*max(0,2*t-tail)**2+K*max(0,t-tail)**2
                cap = min(cap, (1+t*t*d-dist)/(2*t))
            for j in range(first-1,last):
                m[j] = min(m[j], z[j]**2 + d - 2*z[j]*cap)
    digits = []
    for i,x in enumerate(z):
        r = [max(0,min(x*a-floor(x*a),ceil(x*a)-x*b)) for a,b in zip(L,U)]
        box = prod(cos(pi*d) for d in r)
        taild = max(0,min(x,1/tail-x))**2 * max(0,1-sum(a*a for a in U))
        p = box*exp(-gauss*taild)
        if (i+1)*top <= 2500000:
            p = min(p,prod(cos(pi*x*d) for d in L)*exp(-gauss*x*x*(1-sum(a*a for a in L))))
        if i<fmax:
            p = min(p, exp(-gauss*min(4,m[i])))
        digits.append(max(0, floor((1-p)*10**8)-8))
    scores = [sum(c*d for c,d in zip(w,digits)) for w in weights]
    n = scores.index(max(scores))
    assert scores[n] >= 79404160000000000, (l,u,T,scores)
    margins.append(scores[n]-79404160000000000)
    hist[n] += 1
    v = 0
    for d in reversed(digits[:len(weights[n])]): v = v*100000001+d
    return f"(.useRow {n} {v})"

it = iter(cert["tree"])
chunks = []
def visit(l,u,t):
    node = next(it)
    if node is None:
        if (sum(l[:2])>=1182000 or sum(l[:4])>=1842000 or
            sum(x*x for x in l)>10**12 or any(a>b for a,b in zip(l,u))):
            return ".skip",1
        return propose(l,u,t),1
    i,b=node
    if i<0:
        a,na=visit(l,u,b)
        d,nd=visit(l+[b],u+[t],t)
    else:
        a,na=visit(l,u[:i]+[min(x,b) for x in u[i:]],min(b,t))
        d,nd=visit([max(x,b) for x in l[:i+1]]+l[i+1:],u,t)
    s=f"(.branch {a}\n {d})"
    if na+nd<40: return s,na+nd
    name=f"rows{len(chunks)}"
    chunks.append(f"def {name} : Table := {s}\n")
    return name,1

s,_=visit([],[],800000)
assert not list(it) and sum(hist)==3928
print('counts',hist, 'minimum integer excess',min(margins))
out="""module
public import Fourier.Phase3.Arithmetic
@[expose] public section
namespace Fourier.Cert

set_option maxRecDepth 4096
set_option maxHeartbeats 100000000
"""
out+="".join(chunks)+f"def witnesses : Table := {s}\n"
out+="""
theorem arithmetic_ok : check certificate witnesses root = true := by decide +kernel

theorem discharge {x : Nat → Nat} (hx : Allowed x) {Q : Prop}
    {P : Box → Nat → Nat → Prop}
    (step : ∀ b n v, P b n v → enough n v = true → Fits x b → Q)
    (hp : Each P certificate witnesses root) : Q :=
  certificate_sound hx (check_sound step _ _ _ arithmetic_ok hp)
end Fourier.Cert
"""
Path('Fourier/Phase3/Witnesses.lean').write_text(out)
