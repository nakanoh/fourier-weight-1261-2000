module
public import Fourier.Phase3.Regular

/-!
# Product bounds computed from a coefficient box

For the first n coordinates, `gap` measures separation of the scaled
interval from integers. The tail slope uses the upper endpoint of
coordinate n and the remaining squared mass. Both inputs and the final
digit use natural numbers. No rounding of the unknown real vector occurs.
-/
@[expose] public section
namespace Fourier.BoxBound
open Finset Real Fourier.Cert

def gap (j l u : ℕ) : ℕ :=
  let q := j*l / 5000000
  min (j*l - 5000000*q) (5000000*(q+1) - j*u)

def gaps (b : Box) (j i : ℕ) := gap j (b.lo i) (b.hi i)
def mass (b : Box) (n : ℕ) := 1000000000000 - sqSum b.hi n

def slope (b : Box) (n j : ℕ) :=
  min (j * 1000000) (5000000000000 / b.hi n - j * 1000000)

def energy (b : Box) (n j : ℕ) :=
  sqSum (gaps b j) n * 1000000000000 + slope b n j ^ 2 * mass b n

def numerator (b : Box) (n j : ℕ) := 3141592 ^ 2 * energy b n j
def denominator : ℕ := 2 * 1000000 ^ 2 * 5000000 ^ 2 * 1000000000000

def rounded (b : Box) (n j : ℕ) :=
  Fixed.upper (numerator b n j) denominator 18 * 100000000 / Fixed.scale + 1

def digit (b : Box) (n j : ℕ) := 100000000 - rounded b n j

def check (b : Box) (n : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | _ :: cs, j, v => decide (v % base ≤ digit b n j) && check b n cs (j+1) (v / base)

noncomputable section
variable {m : ℕ}

theorem gap_sound (j l u k : ℕ) (x : ℝ)
    (hl : (l : ℝ) ≤ 1000000*x) (hu : 1000000*x ≤ u) :
    (gap j l u : ℝ) / 5000000 ≤ |(j : ℝ)/5*x - k| := by
  let q := j*l / 5000000
  have hq : 5000000*q ≤ j*l := Nat.mul_div_le _ _
  rcases le_or_gt k q with hk|hk
  · have hd : gap j l u + 5000000*k ≤ j*l := by
      have h : gap j l u ≤ j*l - 5000000*q := Nat.min_le_left _ _
      omega
    have hd' : (gap j l u : ℝ) + 5000000*k ≤ (j : ℝ)*l := by exact_mod_cast hd
    apply le_trans _ (le_abs_self _)
    linarith only [hd', mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) j)]
  · by_cases h : j*u ≤ 5000000*(q+1)
    · have hd : gap j l u + j*u ≤ 5000000*k := by
        have hg : gap j l u ≤ 5000000*(q+1) - j*u := Nat.min_le_right _ _
        omega
      have hd' : (gap j l u : ℝ) + (j : ℝ)*u ≤ 5000000*k := by exact_mod_cast hd
      apply le_trans _ (neg_le_abs _)
      linarith only [hd', mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) j)]
    · have hz : gap j l u = 0 := by
        have hg : gap j l u ≤ 5000000*(q+1) - j*u := Nat.min_le_right _ _
        omega
      rw [hz, Nat.cast_zero, zero_div]
      exact abs_nonneg _

def headSet (m n : ℕ) := univ.filter (fun i : Fin m => i.val < n)

theorem sum_formula (f : ℕ → ℕ) (n : ℕ) (hn : n ≤ m) :
    (∑ i ∈ headSet m n, (f i.val : ℝ)^2) = (sqSum f n : ℝ) := by
  change Prefix (fun i : Fin m => (f i.val : ℝ)^2) n = _
  induction n with
  | zero => simp [prefix_zero, sqSum]
  | succ n ih =>
    rw [prefix_succ _ (show n < m from hn), ih (by omega), sqSum, Nat.cast_add, Nat.cast_mul, sq]

theorem tail_energy (a : Fin m → ℝ) (hn : ∑ i, a i ^ 2 = 1) (ha : ∀ i, 0 ≤ a i)
    (b : Box) (hb : InBox a b) (n : ℕ) (hm : n < m) :
    (mass b n : ℝ) / 1000000000000 ≤ ∑ i ∈ (headSet m n)ᶜ, a i ^ 2 := by
  have hs : 1000000000000 * (∑ i ∈ headSet m n, a i ^ 2) ≤ (sqSum b.hi n : ℝ) := by
    rw [← sum_formula b.hi n hm.le, mul_sum]
    apply sum_le_sum
    intro i _
    linarith only [pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 1000000) (ha i)) (hb i).2 2]
  unfold mass
  by_cases e : sqSum b.hi n ≤ 1000000000000
  · rw [Nat.cast_sub e, Nat.cast_ofNat]
    have h := sum_add_sum_compl (headSet m n) (fun i => a i ^ 2)
    linarith only [h, hn, hs]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge e), Nat.cast_zero, zero_div]
    exact sum_nonneg fun _ _ => sq_nonneg _

theorem tail_bound (a : Fin m → ℝ) (hn : ∑ i, a i ^ 2 = 1) (ha : ∀ i, 0 ≤ a i)
    (hs : Antitone a) (b : Box) (hb : InBox a b) (n j : ℕ) (hm : n < m) :
    |∏ i ∈ (headSet m n)ᶜ, cos (π * ((j : ℝ)/5*a i))| ≤
      exp (-(π^2/2) * (((slope b n j : ℝ)/5000000)^2 * ((mass b n : ℝ)/1000000000000))) := by
  by_cases hw : slope b n j = 0
  · rw [hw, Nat.cast_zero, zero_div, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, exp_zero, abs_prod]
    calc
      _ ≤ ∏ _i ∈ (headSet m n)ᶜ, (1:ℝ) :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_cos_le_one _)
      _ = _ := by simp
  have h₁ : (slope b n j : ℝ) ≤ (j : ℝ)*1000000 := by
    exact_mod_cast (show slope b n j ≤ j*1000000 from Nat.min_le_left _ _)
  have h₂ : ((slope b n j : ℝ) + (j : ℝ)*1000000) * b.hi n ≤ 5000000000000 := by
    have h₃ : slope b n j + j*1000000 ≤ 5000000000000 / b.hi n := by
      have h : slope b n j ≤ 5000000000000 / b.hi n - j*1000000 := Nat.min_le_right _ _
      omega
    exact_mod_cast ((Nat.mul_le_mul_right (b.hi n) h₃).trans (Nat.div_mul_le_self _ _))
  apply Nearest.prod_tail _ _ (T := (b.hi n : ℝ)/1000000)
    (fun i _ => ha i) _ (by positivity) (by linarith only [h₁])
    (by linarith only [h₂]) (tail_energy a hn ha b hb n hm)
  intro i hi
  have hi' : n ≤ i.val := Nat.le_of_not_gt fun h =>
    (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _, h⟩)
  apply le_trans (hs (show (⟨n,hm⟩ : Fin m) ≤ i from hi'))
  have h : 1000000 * a ⟨n,hm⟩ ≤ (b.hi n : ℝ) := (hb ⟨n,hm⟩).2
  linarith only [h]

theorem head_bound (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i)
    (b : Box) (hb : InBox a b) (n j : ℕ) (hm : n < m) :
    |∏ i ∈ headSet m n, cos (π * ((j : ℝ)/5*a i))| ≤
      exp (-(π^2/2) * ((sqSum (gaps b j) n : ℝ) / 5000000^2)) := by
  let k := fun i => ⌊(j : ℝ)/5 * a i + 1/2⌋₊
  apply Trig.prod_gaussian _ (k := k) (fun i _ =>
    (Trig.nearest (mul_nonneg (by positivity) (ha i))).1)
  rw [← sum_formula (gaps b j) n hm.le, sum_div]
  apply sum_le_sum
  intro i _
  rw [← div_pow, ← sq_abs ((j:ℝ)/5 * a i - k i)]
  exact pow_le_pow_left₀ (by positivity)
    (gap_sound j _ _ _ (a i) (hb i).1 (hb i).2) 2

/-- Keep the cosine factors on the explicit coordinates. All the radii
and the exponent here are determined by the integer endpoints. -/
theorem sharp_product (a : Fin m → ℝ) (hn : ∑ i, a i ^ 2 = 1) (ha : ∀ i, 0 ≤ a i)
    (hs : Antitone a) (b : Box) (hb : InBox a b) (n j : ℕ) (hm : n < m) :
    |∏ i, cos (Poly.freq j * a i)| ≤
      (∏ i ∈ headSet m n, cos (π * ((gaps b j i.val : ℝ)/5000000))) *
        exp (-(π^2/2) * (((slope b n j : ℝ)/5000000)^2 * ((mass b n : ℝ)/1000000000000))) := by
  let k := fun i => ⌊(j : ℝ)/5 * a i + 1/2⌋₊
  have hh : |∏ i ∈ headSet m n, cos (π * ((j : ℝ)/5*a i))| ≤
      ∏ i ∈ headSet m n, cos (π * ((gaps b j i.val : ℝ)/5000000)) := by
    apply Trig.prod_box _ (k := k) (l := fun i => (b.lo i.val : ℝ) / 1000000)
      (u := fun i => (b.hi i.val : ℝ) / 1000000)
      (fun i _ => (Trig.nearest (mul_nonneg (by positivity) (ha i))).1) _ (fun _ _ => by positivity)
    · intro i _ x hx j'
      apply gap_sound j _ _ j' x
      · linarith only [hx.1]
      · linarith only [hx.2]
    · intro i _
      exact ⟨by linarith only [(hb i).1], by linarith only [(hb i).2]⟩
  have hf (i : Fin m) : Poly.freq j * a i = π * ((j : ℝ) / 5 * a i) := by
    unfold Poly.freq
    ring
  simp only [hf]
  rw [← prod_mul_prod_compl (headSet m n), abs_mul]
  exact mul_le_mul hh (tail_bound a hn ha hs b hb n j hm) (abs_nonneg _) ((abs_nonneg _).trans hh)

theorem exponent_le (b : Box) (n j : ℕ) :
    -(π^2/2) * ((sqSum (gaps b j) n : ℝ) / 5000000^2) +
      -(π^2/2) * (((slope b n j : ℝ)/5000000)^2 * ((mass b n : ℝ)/1000000000000)) ≤
    -(numerator b n j : ℝ) / denominator := by
  have hp : (3141592 : ℝ) / 1000000 ≤ π := by linarith only [Trig.pi_interval.1]
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3141592 / 1000000) hp 2
  have hh := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) (energy b n j))
  unfold numerator denominator energy at *
  push_cast at hh ⊢
  linarith only [hh]

/-- Gaussian relaxation of the head factors, suitable for direct
natural-number comparison with an existing leaf witness. -/
theorem product_bound (a : Fin m → ℝ) (hn : ∑ i, a i ^ 2 = 1) (ha : ∀ i, 0 ≤ a i)
    (hs : Antitone a) (b : Box) (hb : InBox a b) (n j : ℕ) (hm : n < m) :
    ∏ i, cos (Poly.freq j * a i) ≤ exp (-(numerator b n j : ℝ) / denominator) := by
  have hh := head_bound a ha b hb n j hm
  have ht := tail_bound a hn ha hs b hb n j hm
  have h := mul_le_mul hh ht (abs_nonneg _) (exp_pos _).le
  rw [← abs_mul, prod_mul_prod_compl, ← exp_add] at h
  have hf (i : Fin m) : Poly.freq j * a i = π * ((j : ℝ) / 5 * a i) := by
    unfold Poly.freq
    ring
  simp only [hf]
  exact (le_abs_self _).trans (h.trans (exp_le_exp.mpr (exponent_le b n j)))

theorem rounded_upper (b : Box) (n j : ℕ) :
    100000000 * exp (-(numerator b n j : ℝ) / denominator) ≤ (rounded b n j : ℝ) := by
  have he := Fixed.exp_upper (numerator b n j) denominator 18 (by decide)
  have hr := Fixed.up_div (Fixed.upper (numerator b n j) denominator 18 * 100000000)
    Fixed.scale (by decide)
  refine le_trans (mul_le_mul_of_nonneg_left he (by norm_num)) (le_trans ?_ hr)
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem digit_sound (a : Fin m → ℝ) (hn : ∑ i, a i ^ 2 = 1) (ha : ∀ i, 0 ≤ a i)
    (hs : Antitone a) (b : Box) (hb : InBox a b) (n j : ℕ) (hm : n < m) :
    (digit b n j : ℝ) ≤ 100000000 * (1 - ∏ i, cos (Poly.freq j * a i)) := by
  have hp := product_bound a hn ha hs b hb n j hm
  unfold digit
  by_cases h : rounded b n j ≤ 100000000
  · rw [Nat.cast_sub h, Nat.cast_ofNat]
    linarith only [hp, rounded_upper b n j]
  · have he : exp (-(numerator b n j : ℝ) / denominator) ≤ 1 :=
      exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
    linarith only [he, hp]

theorem valid (a : Fin m → ℝ) (hn : ∑ i, a i ^ 2 = 1) (ha : ∀ i, 0 ≤ a i)
    (hs : Antitone a) (b : Box) (hb : InBox a b) (n : ℕ) (hm : n < m)
    (cs : List ℕ) (j v : ℕ) (h : check b n cs j v = true) :
    Poly.ValidDigits a cs j v := by
  induction cs generalizing j v with
  | nil => trivial
  | cons c cs ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Poly.ValidDigits]
    have hd : ((v % base : ℕ) : ℝ) ≤ digit b n j := by exact_mod_cast h.1
    exact ⟨hd.trans (digit_sound a hn ha hs b hb n j hm), ih _ _ h.2⟩

theorem leaf (hG : Poly.Minorants) (a : Fin m → ℝ) (hn : ∑ i, a i ^ 2 = 1)
    (ha : ∀ i, 0 ≤ a i) (hs : Antitone a) (b : Box) (hb : InBox a b)
    (n : ℕ) (hm : n < m) (row v : ℕ)
    (h : check b n (coeffs row) 1 v = true) (he : enough row v = true) :
    √(1261/2000) < Books.AnalysisOfBooleanFunctions.F a :=
  Poly.F_large hG a row v (valid a hn ha hs b hb n hm _ _ _ h) he


end

/-- Produce a candidate directly from integer endpoints, without importing
any per-frequency proposals from the witness search. -/
def pack (b : Box) (n j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => digit b n j + base * pack b n (j+1) k

theorem pack_checked (b : Box) (n : ℕ) (cs : List ℕ) (j : ℕ) :
    check b n cs j (pack b n j cs.length) = true := by
  induction cs generalizing j with
  | nil => rfl
  | cons c cs ih =>
    have hd : digit b n j < base := Nat.lt_succ_of_le (Nat.sub_le _ _)
    rw [check, List.length_cons, pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
      Nat.add_mul_div_left _ _ (by decide : 0 < base), Nat.div_eq_of_lt hd,
      Nat.zero_add, ih, Bool.and_true, decide_eq_true_eq]

/-- The first leaf in preorder after the five successive left cuts. -/
def firstBox : Box :=
  (((((root.left 0 560000).left 0 420000).left 0 210000).left 0 189000).left 0 113400)

theorem first_enough : enough 4 (pack firstBox 0 1 (coeffs 4).length) = true := by
  decide +kernel

theorem first_leaf (hG : Poly.Minorants) {m : ℕ} (a : Fin m → ℝ)
    (hn : ∑ i, a i ^ 2 = 1) (ha : ∀ i, 0 ≤ a i) (hs : Antitone a)
    (hm : 0 < m) (hb : InBox a firstBox) :
    √(1261/2000) < Books.AnalysisOfBooleanFunctions.F a :=
  leaf hG a hn ha hs firstBox hb 0 hm 4 _ (pack_checked _ _ _ _) first_enough

/-- For mixed certificates, only those proposed digits which exceed
the box estimate require a separate estimate on the product. -/
def Remaining {m : ℕ} (a : Fin m → ℝ) (b : Box) (n : ℕ) : List ℕ → ℕ → ℕ → Prop
  | [], _, _ => True
  | _ :: cs, j, v =>
    (digit b n j < v % base →
      ((v % base : ℕ) : ℝ) ≤ 100000000 * (1 - ∏ i, cos (Poly.freq j * a i))) ∧
    Remaining a b n cs (j+1) (v / base)

theorem mixed_valid {m : ℕ} (a : Fin m → ℝ) (hn : ∑ i, a i ^ 2 = 1)
    (ha : ∀ i, 0 ≤ a i) (hs : Antitone a) (b : Box) (hb : InBox a b)
    (n : ℕ) (hm : n < m) (cs : List ℕ) (j v : ℕ)
    (h : Remaining a b n cs j v) : Poly.ValidDigits a cs j v := by
  induction cs generalizing j v with
  | nil => trivial
  | cons c cs ih =>
    rw [Remaining] at h
    rw [Poly.ValidDigits]
    refine ⟨?_, ih _ _ h.2⟩
    rcases le_or_gt (v % base) (digit b n j) with hd|hd
    · exact le_trans (by exact_mod_cast hd) (digit_sound a hn ha hs b hb n j hm)
    · exact h.1 hd

end Fourier.BoxBound
