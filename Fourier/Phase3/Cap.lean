module
public import Fourier.Phase3.BoxBound

/-! Upper bounds for an ordered nearest-label score. Everything in the
certificate evaluator is a natural number. A positive trial t is given
in millionths and the returned upper bound is scaled by ten billion. -/
@[expose] public section
namespace Fourier.Cap
open Fourier.Cert Fourier.Nearest Fourier.BoxBound Finset

def tag (h k i : ℕ) : ℕ := bif Nat.blt i h then 2 else bif Nat.blt i (h+k) then 1 else 0

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

def endSum (b : Box) (n h k : ℕ) : ℕ :=
  total (fun i => b.hi i * tag h k i) n +
    (2*(h-n) + (h+k-max n h))*b.hi n

def delta (b : Box) (h k t i : ℕ) : ℕ :=
  let x := t * tag h k i
  max (b.lo i - x) (x - b.hi i)

def penalty (b : Box) (n h k t : ℕ) : ℕ :=
  sqSum (delta b h k t) n +
    ((h-n)*(2*t-b.hi n)^2 + (h+k-max n h)*(t-b.hi n)^2)

def upper (b : Box) (n h k t : ℕ) : ℕ :=
  bif Nat.ble t 0 then 10000 * endSum b n h k
  else (1000000000000 + t*t*(4*h+k) - penalty b n h k t)*10000/(2*t)+1

noncomputable section
variable {m : ℕ}

theorem tag_eq (h k : ℕ) (i : Fin m) : tag h k i.val = label h k i := by
  simp only [tag,label,Bool.cond_eq_ite,Nat.blt_eq]

theorem total_eq (f : ℕ → ℕ) (n : ℕ) (hn : n ≤ m) :
    (∑ i ∈ headSet m n, (f i.val : ℝ)) = total f n := by
  change Prefix (fun i : Fin m => (f i.val : ℝ)) n = _
  induction n with
  | zero => simp [prefix_zero,total]
  | succ n ih =>
    rw [prefix_succ _ (show n < m from hn),ih (by omega),total,Nat.cast_add]

theorem tail_constant (n h : ℕ) (hh : h ≤ m) (x : ℝ) :
    (∑ i ∈ (headSet m n)ᶜ, if i.val < h then x else 0) = ((h-n : ℕ) : ℝ)*x := by
  let f (i : Fin m) := if i.val < h then x else 0
  have hc (d : ℕ) (hd : d ≤ m) : Prefix (fun _ : Fin m => x) d = (d:ℝ)*x := by
    rw [← firstN hd, Prefix, Prefix,sum_mul]
    simp only [one_mul]
  have he : ∑ i ∈ headSet m n, f i = Prefix (fun _ : Fin m => x) (min n h) := by
    rw [headSet,Prefix,sum_filter,sum_filter]
    apply sum_congr rfl
    intro i _
    unfold f
    split_ifs <;> first | rfl | omega
  have hall : ∑ i, f i = Prefix (fun _ : Fin m => x) h := by rw [Prefix,sum_filter]
  have hu := sum_add_sum_compl (headSet m n) f
  rw [he,hall,hc _ (by omega),hc h hh] at hu
  change (∑ i ∈ (headSet m n)ᶜ, f i) = _
  have hd : min n h + (h-n) = h := by omega
  have hd' : ((min n h : ℕ):ℝ) + ((h-n : ℕ):ℝ) = h := by exact_mod_cast hd
  linarith only [hu,congrArg (fun a : ℝ => a*x) hd']

theorem tail_sum (n h k : ℕ) (hf : h+k ≤ m) (f : ℕ → ℝ) (hz : f 0 = 0) :
    (∑ i ∈ (headSet m n)ᶜ, f (label h k i)) =
      ((h-n : ℕ) : ℝ)*f 2 + ((h+k-max n h : ℕ) : ℝ)*f 1 := by
  have e (i : Fin m) : f (label h k i) =
      (if i.val < h then f 2 - f 1 else 0) + (if i.val < h+k then f 1 else 0) := by
    unfold label
    split_ifs <;> first | omega | simp [hz]
  simp only [e,sum_add_distrib,tail_constant _ _ hf,tail_constant _ _ (show h ≤ m by omega)]
  have hc : ((h-n : ℕ):ℝ) + ((h+k-max n h : ℕ):ℝ) = ((h+k-n : ℕ):ℝ) := by
    exact_mod_cast (show (h-n)+(h+k-max n h) = h+k-n by omega)
  rw [← hc]
  ring

theorem cap_tail (a : Fin m → ℝ) (hs : Antitone a) (b : Box) (hb : InBox a b)
    {n : ℕ} (hm : n < m) {i : Fin m} (hi : i ∈ (headSet m n)ᶜ) :
    1000000 * a i ≤ b.hi n := by
  have hi' : n ≤ i.val := by simpa [headSet] using hi
  have e := hs (show (⟨n,hm⟩ : Fin m) ≤ i from hi')
  exact (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 1000000)).trans (hb ⟨n,hm⟩).2

theorem endSum_sound (a : Fin m → ℝ) (hs : Antitone a) (b : Box) (hb : InBox a b)
    (n h k : ℕ) (hm : n < m) (hf : h+k ≤ m) :
    1000000 * (Prefix a h + Prefix a (h+k)) ≤ (endSum b n h k : ℝ) := by
  rw [← label_score,mul_sum,← sum_add_sum_compl (headSet m n),endSum,Nat.cast_add]
  apply add_le_add
  · rw [← total_eq _ _ hm.le]
    apply sum_le_sum
    intro i _
    rw [Nat.cast_mul,tag_eq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb i).2 (by positivity)
  · have he := tail_sum n h k hf (fun v => (v:ℝ) * (b.hi n : ℝ)) (by simp)
    refine le_trans (b := ∑ i ∈ (headSet m n)ᶜ, (label h k i : ℝ) * (b.hi n : ℝ)) ?_ ?_
    · apply sum_le_sum
      intro i hi
      rw [← mul_assoc,mul_comm (label h k i : ℝ)]
      exact mul_le_mul_of_nonneg_right (cap_tail a hs b hb hm hi) (by positivity)
    rw [he]
    push_cast
    exact le_of_eq (by ring)

def residual (b : Box) (n h k t : ℕ) (i : Fin m) : ℕ :=
  if i.val < n then delta b h k t i.val else t * label h k i - b.hi n

theorem residual_sum (b : Box) (n h k t : ℕ) (hm : n < m) (hf : h+k ≤ m) :
    (∑ i : Fin m, (residual b n h k t i : ℝ)^2) = penalty b n h k t := by
  rw [← sum_add_sum_compl (headSet m n),penalty,Nat.cast_add]
  congr 1
  · rw [← sum_formula _ _ hm.le]
    apply sum_congr rfl
    intro i hi
    rw [residual,ite_eq_left (mem_filter.mp hi).2]
  · let f := fun z => (((t*z - b.hi n : ℕ) : ℝ)^2)
    refine Eq.trans (b := ∑ i ∈ (headSet m n)ᶜ, f (label h k i)) ?_ ?_
    · apply sum_congr rfl
      intro i hi
      rw [residual,ite_eq_right (by simpa [headSet] using hi : ¬i.val < n)]
    rw [tail_sum n h k hf f (by simp [f])]
    simp only [f,Nat.mul_one,Nat.mul_comm t 2,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]

theorem nat_sub_le_abs (u v : ℕ) (x y : ℝ) (h : (u:ℝ)-v ≤ x-y) :
    ((u-v : ℕ):ℝ) ≤ |x-y| := by
  rcases le_total v u with e|e
  · rw [Nat.cast_sub e]
    exact h.trans (le_abs_self _)
  rw [Nat.sub_eq_zero_of_le e,Nat.cast_zero]
  exact abs_nonneg _

theorem residual_bound (a : Fin m → ℝ) (hs : Antitone a) (b : Box) (hb : InBox a b)
    (n h k t : ℕ) (hm : n < m) (i : Fin m) :
    ((residual b n h k t i : ℝ) / 1000000)^2 ≤
      (a i - (t:ℝ)/1000000 * label h k i)^2 := by
  rw [← sq_abs (a i - _)]
  apply pow_le_pow_left₀ (by positivity)
  have abs_e (x : ℝ) : |x| * 1000000 = |x*1000000| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1000000)]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1000000), abs_e]
  rw [show (a i - (t:ℝ)/1000000 * label h k i)*1000000 =
      1000000*a i - ((t*label h k i : ℕ):ℝ) by push_cast;ring]
  rw [residual]
  split
  · rw [delta,tag_eq,Nat.cast_max]
    apply max_le
    · exact nat_sub_le_abs _ _ _ _ (sub_le_sub_right (hb i).1 _)
    rw [abs_sub_comm]
    exact nat_sub_le_abs _ _ _ _ (sub_le_sub_left (hb i).2 _)
  · rename_i hi
    rw [abs_sub_comm]
    exact nat_sub_le_abs _ _ _ _ (sub_le_sub_left (cap_tail a hs b hb hm
      (by simpa [headSet] using hi : i ∈ (headSet m n)ᶜ)) _)

theorem trial_sound (a : Fin m → ℝ) (hn : ∑ i, a i^2=1) (hs : Antitone a)
    (b : Box) (hb : InBox a b) (n h k t : ℕ) (hm : n < m) (hf : h+k ≤ m) (ht : 0 < t) :
    10000000000 * (Prefix a h + Prefix a (h+k)) ≤
      (((1000000000000 + t*t*(4*h+k) - penalty b n h k t)*10000/(2*t)+1 : ℕ) : ℝ) := by
  let d := 4*h+k
  let D := 1000000000000 + t*t*d
  let e := penalty b n h k t
  have h' := Trig.score_cauchy univ hn (k := label h k) (r := (t:ℝ)/1000000)
    (δ := fun i => (residual b n h k t i : ℝ) / 1000000)
    (by positivity) (fun i _ => residual_bound a hs b hb n h k t hm i)
  simp only [label_score,label_sq _ _ hf,div_pow,← sum_div,residual_sum b n h k t hm hf] at h'
  rw [le_div_iff₀ (by positivity)] at h'
  have hsub : (D:ℝ) - e ≤ ((D-e : ℕ):ℝ) := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show D ≤ D-e+e by omega)
  refine le_trans (b := ((D-e : ℕ):ℝ)*10000 / ((2*t : ℕ):ℝ)) ?_ ?_
  · apply (le_div_iff₀ (by positivity)).mpr
    unfold D d e at *
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h' hsub ⊢
    linarith only [h',hsub]
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using Fixed.up_div ((D-e)*10000) (2*t) (by omega)

/-- Both branches upper-bound the score in units of 10^(-10). -/
theorem upper_sound {m : ℕ} (a : Fin m → ℝ) (hn : ∑ i, a i^2=1) (hs : Antitone a)
    (b : Cert.Box) (hb : Cert.InBox a b) (n h k t : ℕ) (hm : n < m) (hf : h+k ≤ m) :
    10000000000 * (Cert.Prefix a h + Cert.Prefix a (h+k)) ≤ (upper b n h k t : ℝ) := by
  simp only [upper,Bool.cond_eq_ite,Nat.ble_eq]
  split
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [endSum_sound a hs b hb n h k hm hf]
  · exact trial_sound a hn hs b hb n h k t hm hf (by omega)

end
end Fourier.Cap
