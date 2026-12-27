from pathlib import Path
head="""module
public import Fourier.Phase2.Table
@[expose] public section
namespace Fourier.Grid
set_option maxHeartbeats 100000000
set_option maxRecDepth 4096
"""
parts=[]
for idx in range(4):
 start=idx*4000
 end=16000+1 if idx==3 else start+4000
 content=head
 for k in range(start,end,125):
    n=min(125,end-k)
    content+=f'theorem grid{k} : checks fastEndpoint {k} {n} = true := by decide +kernel\n'
    parts.append((k,n))
 content+='end Fourier.Grid\n'
 Path(f'Fourier/Phase2/Slice{idx}.lean').write_text(content)
s=head
for a in range(0,16001,500):
 n=min(500,16001-a)
 s+=f'theorem lut{a} : checks correct {a} {n} = true := by decide +kernel\n'
s+='end Fourier.Grid\n'
Path("Fourier/Phase2/Values.lean").write_text(s)

s="""module
public import Fourier.Phase2.Values
"""+"".join(f"public import Fourier.Phase2.Slice{i}\n" for i in range(4))+"""
@[expose] public section
namespace Fourier.Grid
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096

theorem combine {P : Nat → Bool} {a b c d : Nat}
    (l : ∀ m, a ≤ m → m < b → P m = true)
    (r : ∀ m, c ≤ m → m < d → P m = true) (h : b = c) :
    ∀ m, a ≤ m → m < d → P m = true := by
  intro m ha hd
  by_cases e : m < b
  · exact l m ha e
  · exact r m (by omega) hd

"""
def join(prefix,pieces):
 if len(pieces)==1:return f'(checks_spec _ _ _ {prefix}{pieces[0][0]})'
 i=len(pieces)//2
 return f'(combine {join(prefix,pieces[:i])}\n    {join(prefix,pieces[i:])} rfl)'
s+='theorem correct_all : ∀ m, 0 ≤ m → m < 16001 → correct m = true :=\n  '+join('lut',[(i,0) for i in range(0,16001,500)])+'\n\n'
s+='theorem fast_all : ∀ m, 0 ≤ m → m < 16001 → fastEndpoint m = true :=\n  '+join('grid',parts)+'\n\n'
s+="""
theorem fast_eq (n : Nat) : fast n = loss n := by
  let t := min (n%32000) (32000-n%32000)
  have h : t ≤ 16000 := by unfold t; omega
  have e : readLoss t = loss t := eq_of_beq (correct_all t (Nat.zero_le _) (by omega))
  have u : t%32000 = t := Nat.mod_eq_of_lt (by omega)
  have v : min t (32000-t) = t := Nat.min_eq_left (by omega)
  change readLoss t = _
  rw [e]
  unfold loss
  simp only [u,v]
  rfl

theorem totals (m : Nat) (cs : List Nat) (j : Nat) : fastTotal m cs j = total m cs j := by
  induction cs generalizing j with
  | nil => rfl
  | cons c cs ih => rw [fastTotal, total, fast_eq, ih]

theorem endpoints (m : Nat) (hm : m ≤ 16000) : endpoint m = true := by
  have h := fast_all m (Nat.zero_le _) (by omega)
  rw [fastEndpoint, totals] at h
  exact h

end Fourier.Grid
"""
Path('Fourier/Phase2/Endpoints.lean').write_text(s)
