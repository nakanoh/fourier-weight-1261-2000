module
public import Fourier.Phase1.BlocksCoverage
public import Fourier.Phase3.RealTree

/-!
# Lookup of projection bounds

Each page has up to 73 fields of 44 bits. Field j represents the score
bound for k = 2*j in units of 10^(-10). Zero means no entry. The pages
are checked below against the 309 original rows and the three special cuts.
-/
@[expose] public section
namespace Fourier.Lookup
open Fourier.Blocks Fourier.Cert

def page (h : ℕ) : ℕ :=
  if 16 ≤ h then 0 else
  (if h < 8 then
 (if h < 4 then
 (if h < 2 then
 (if h < 1 then
 0x1b988e275001b66ddf82001b34d39b0001b026d142001acfa867b001a9c8372d001a68fc39b001a3510244001a00bd0fa0019cc008ad001996d824d00196140f7700192b3891b0018f4bbe650018bdc80f200188659d7d00184e6e332001816019ea0017dd1097e0017a3974e500176991f1600172efc6260016f3d25b90016b80f70200167baee5200163eabb1800160100a520015c2a81ab0015839c6ce001543d75a2001503522bb0014c2062ad00147febdd700143cfb7b60013f92cc740013b47699500136ecfc9d0013282df880012e0864ff001297cd10500124df58f7001202f25fd0011b6b4b460011692c87900111a489b50010c9f5dcd0010781fb2a001024af607000fcf8be00000f789944e000f1fb90a9000ec4c8dc0000e67a21e6000e0819a30000da5fdf9a000d4117496000cd92491a000c6ddb5be000bfee3c42000b8bd67d1000b143778e000a9770921000a14c927000098b59bde0008f9fa51700085f27eb30007b8dbe5b00070450df600063dd17160005624e11c000449eae500002c086e30000000000000 else
 0x1251b1fb3001206d84c90011bac77d800116d6ffda00111ec0dd00010cea7cc200107d10a6c001029e59af000fd50e65c000f7e70534000f25ee177000ecb66e3e000e6eb6199000e0fb2fad000dae2f24a000d49f6198000ce2cc7e2000c786d5a4000c0a89a38000b98c493e000b22b186e000aa7cf178000a2781c910009a10b7bb0009137f10400087da7fe60007ddd07fc0007310e45b0006708443800058bdad19000000000000) else
 (if h < 3 then
 0x12756478500122af4d620011df52f580011926fbb40011443aaca0010f4a1a130010a391380001050f39f2000ffcb17e0000fa6b095e000f4ed3e8e000ef4fb6be000e9902ce0000e3ac19fb000dda09a50000d76a6878000d0eb4ba2000ca304fa6000c334a87d000bbef641d000b4553cc8000ac57b38e000a3e39d350009adecc140009244e7ff000894eb7fc000800bcc6b00070a71c80000000000000 else
 0x127a6c76e00122fa083e0011e39903a001196457b6001147939ba0010f76fb550010a5c3f68001052781c4000ffd714b9000fa691c34000f4db7555000ef2bc2a4000e9574c54000e35af40e000dd331ef8000d6db9869000d04f6868000c988a067000c28016e7000bb38247e000b3bb7edf000abea30e3000a3bae6d80009b2933ee000924e8c420008a0a9c92000000000000)) else
 (if h < 6 then
 (if h < 5 then
 0x1272e4361001227f6d860011dbcded700118e5996c00113f890b70010ef4a23100109d8a67100104a364f7000ff53b65a000f9e897d0000f461990b000eebc15c6000e8f38b38000e30548e7000dcee48e6000d6ab2d64000d03825d1000c991185f000c2b1ba6c000bb965161000b43da72f000acaf46fd000a50f311a0009dc2fb62000000000000 else
 0x1273d85a1001228c39e40011dc6c77600118ec180500113faff460010ef2276d00109d0224400104934e50000ff39e306000f9c1d5f0000f428e471000ee6c6f26000e8897c57000e288d6fe000dc651463000d613f192000cf91c9ed000c8db3850000c1ee71bf000bad0caf9000b3aa9642000ad89ada2000000000000) else
 (if h < 7 then
 0x126f05754001223dcbc40011d773bb1001189baba400113aa0f0f0010ea156f3001098079330010448bf66000fef83ed3000f98ad3e8000f3fedab9000ee52d66a000e8857fd5000e293c4d8000dc7be6ac000d63d9e84000cfdc5184000c966307c000c30c2565000bd505fe2000000000000 else
 0x126df19440012229680a0011d5f2724001187f319a001138847990010e79023e001094fd39600104170aca000fec3648d000f9528849000f3c2a891000ee11f0a5000e83ea6a0000e2479e37000dc2d89a3000d5f80ee6000cfd09907000cad61df0000000000000))) else
 (if h < 12 then
 (if h < 10 then
 (if h < 9 then
 0x126a6475e00121f089ef0011d2c1cbc0011852ccdb001136366ae0010e5cb426001093d72ff001040459a2000feb04588000f940efe4000f3b95750000ee196362000e86460d4000e2aa8399000dd209ea4000d85bdbfe000000000000 else
 0x1268759e300121d64b2f0011d1168cc0011837bc2500113483d8e0010e41de080010923874100103ec33fe000fe9b199c000f9300e9a000f3acc319000ee1965d3000e89dfaec000e460f740000000000000) else
 (if h < 11 then
 0x12675efe100121c3581c0011cfcad2e0011820f611001132f34dd0010e26b0060010908211800103dc8170000fea805b7000f9778dd3000f480b9cb000f0661011000000000000 else
 0x12668b0c400121b7f9f40011cf41f3d001181c8e230011330fd680010e31c27f0010921079b0010406f694000ff09cd74000fb536fff000000000000)) else
 (if h < 14 then
 (if h < 13 then
 0x1264e7957001219a5af20011cd30c7100117fd2de9001132c7f810010e65d70400109ddd4200010640cd7c000000000000 else
 0x1265caf0900121b3b9160011cfdc10f0011842ce9e00113a7721d0011056fb15000000000000) else
 (if h < 15 then
 0x1264b8bd400121d989430011da8d0900011a6d2b1f000000000000 else
 0x126d7167c00123d73556000000000000))))

def raw (h k : ℕ) : ℕ :=
  if k%2 = 0 then (page h >>> (44*(k/2))) % 17592186044416 else 0

def cap (h k : ℕ) : ℕ :=
  if k = 0 then
    if h = 1 then 16000000000 else 2 * raw 0 h
  else raw h k

def indexTest (h k : ℕ) : Bool :=
  decide (raw h k = 0) || decide (h = 0 ∧ (k = 2 ∨ k = 4)) ||
  decide (h = 2 ∧ k = 2) || small h k || (decide (h = 0) && large k)

set_option maxHeartbeats 4000000 in
theorem checked_pages : (List.range 37).all
    (fun h => (List.range 73).all (fun j => indexTest h (2*j))) = true := by
  decide +kernel

theorem checked_rows : rows.all (fun r => decide (raw r.h r.k = 10000*r.c)) = true := by
  decide +kernel

theorem raw_index (h k : ℕ) (hd : 4*h+k ≤ 144) : indexTest h k = true := by
  by_cases he : k%2 = 0
  · have hg := List.all_eq_true.mp checked_pages h (List.mem_range.mpr (by omega))
    have h' : indexTest h (2*(k/2)) = true :=
      List.all_eq_true.mp hg (k/2) (List.mem_range.mpr (by omega))
    rw [show 2*(k/2)=k by omega] at h'
    exact h'
  · simp [indexTest,raw,he]

theorem raw_sound {m : ℕ} (a : Fin m → ℝ)
    (hp : Prefix a 2 < 1182/1000) (hu : Prefix a 4 < 1842/1000)
    (hrow : ∀ r ∈ rows, Prefix a r.h + Prefix a (r.h+r.k) < (r.C : ℝ))
    (h k : ℕ) (hd : 4*h+k ≤ 144) (hv : raw h k ≠ 0) :
    10000000000*(Prefix a h + Prefix a (h+k)) ≤ (raw h k : ℝ) := by
  have hx := raw_index h k hd
  simp only [indexTest, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx
  rcases hx with (((hz | ⟨rfl, rfl|rfl⟩) | ⟨rfl,rfl⟩) | hs) | hl
  · exact False.elim (hv hz)
  · rw [prefix_zero,zero_add,Nat.zero_add,show raw 0 2 = 11820000000 by decide +kernel,
      Nat.cast_ofNat]
    linarith only [hp]
  · rw [prefix_zero,zero_add,Nat.zero_add,show raw 0 4 = 18420000000 by decide +kernel,
      Nat.cast_ofNat]
    linarith only [hu]
  · rw [show raw 2 2 = 30240000000 by decide +kernel,Nat.cast_ofNat,show 2+2 = 4 by decide]
    linarith only [hp,hu]
  · obtain ⟨r,hr,rfl,rfl,_⟩ := coverage h k (.inl (of_decide_eq_true hs))
    have e : raw r.h r.k = 10000*r.c := of_decide_eq_true (List.all_eq_true.mp checked_rows r hr)
    have h' := hrow r hr
    rw [e]
    unfold Row.C at h'
    push_cast at h' ⊢
    linarith only [h']
  · obtain ⟨r,hr,rfl,rfl,_⟩ := coverage h k (.inr ⟨hl.1,of_decide_eq_true hl.2⟩)
    have e : raw r.h r.k = 10000*r.c := of_decide_eq_true (List.all_eq_true.mp checked_rows r hr)
    have h' := hrow r hr
    rw [e]
    unfold Row.C at h'
    push_cast at h' ⊢
    linarith only [h']

theorem cap_sound {m : ℕ} (a : Fin m → ℝ)
    (hc : ∀ i,a i < 4/5) (hp : Prefix a 2 < 1182/1000) (hu : Prefix a 4 < 1842/1000)
    (hrow : ∀ r ∈ rows, Prefix a r.h + Prefix a (r.h+r.k) < (r.C : ℝ))
    (h k : ℕ) (hd : 4*h+k ≤ 144) (he : k%2=0) (hv : cap h k ≠ 0) :
    10000000000*(Prefix a h + Prefix a (h+k)) ≤ (cap h k : ℝ) := by
  by_cases hk : k = 0
  · subst k
    rw [cap,ite_eq_left rfl,Nat.add_zero]
    by_cases hh : h = 1
    · subst h
      rw [ite_eq_left rfl,Nat.cast_ofNat]
      cases m with
      | zero => simp [Prefix]
      | succ m =>
        rw [prefix_succ a (show 0 < m+1 by omega),prefix_zero]
        linarith only [hc ⟨0,by omega⟩]
    · rw [ite_eq_right hh,Nat.cast_mul,Nat.cast_ofNat]
      rw [cap,ite_eq_left rfl,ite_eq_right hh] at hv
      have h' := raw_sound a hp hu hrow 0 h (by omega) (by intro h; simp [h] at hv)
      rw [Nat.zero_add,prefix_zero,zero_add] at h'
      linarith only [h']
  · rw [cap,ite_eq_right hk] at hv ⊢
    exact raw_sound a hp hu hrow h k hd hv

end Fourier.Lookup
