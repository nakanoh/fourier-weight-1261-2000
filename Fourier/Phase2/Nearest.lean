module
public import Fourier.Phase2.Trig
public import Fourier.Phase3.RealTree

@[expose] public section
noncomputable section
namespace Fourier.Nearest
open Finset Cert Real Trig
variable {m : ℕ}

def label (h k : ℕ) (i : Fin m) : ℕ :=
  if i.val < h then 2 else if i.val < h+k then 1 else 0

theorem card_initial (v : Fin m → ℕ) (hv : Antitone v) (u : ℕ) :
    ∃ r ≤ m, ∀ i, u ≤ v i ↔ i.val < r := by
  let s := univ.filter fun i : Fin m => u ≤ v i
  have card (n : ℕ) (hn : n ≤ m) : (univ.filter fun i : Fin m => i.val < n).card = n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' : n < m := hn
      have h : (univ.filter fun i : Fin m => i.val < n+1) =
          insert (⟨n,hn'⟩ : Fin m) (univ.filter fun i => i.val < n) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      rw [h, card_insert_of_notMem (by simp), ih hn'.le]
  refine ⟨s.card, (card_le_univ s).trans_eq (Fintype.card_fin m), ?_⟩
  intro i
  constructor
  · intro hi
    have h : (univ.filter fun j : Fin m => j.val < i.val + 1) ⊆ s := by
      intro j hj
      have hji : j ≤ i := Nat.le_of_lt_succ (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _, hi.trans (hv hji)⟩
    have hc := card_le_card h
    rwa [card _ i.isLt] at hc
  · intro hi
    by_contra! h
    have hs : s ⊆ univ.filter fun j : Fin m => j.val < i.val := by
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra! hij
      exact h.not_ge (((mem_filter.mp hj).2).trans (hv (show i ≤ j from hij)))
    have hc := card_le_card hs
    rw [card _ i.isLt.le] at hc
    exact hi.not_ge hc

theorem as_label (v : Fin m → ℕ) (hv : Antitone v) (hb : ∀ i, v i ≤ 2) :
    ∃ h k, h+k ≤ m ∧ v = label h k := by
  obtain ⟨h,hh,h₂⟩ := card_initial v hv 2
  obtain ⟨l,hl,h₁⟩ := card_initial v hv 1
  have hle : h ≤ l := by
    by_contra! hlt
    let i : Fin m := ⟨l, hlt.trans_le hh⟩
    have e := (h₁ i).mp (le_trans (by decide : 1 ≤ 2) ((h₂ i).mpr hlt))
    exact lt_irrefl l e
  refine ⟨h,l-h,by omega,?_⟩
  funext i
  have ha := h₁ i
  have hc := h₂ i
  have hd := hb i
  unfold label
  split_ifs <;> omega

theorem firstN {n : ℕ} (hn : n ≤ m) : Prefix (fun _ : Fin m => 1) n = (n : ℝ) := by
  induction n with
  | zero => simp [prefix_zero]
  | succ n ih =>
    rw [prefix_succ _ (show n < m from hn), ih (by omega)]
    simp

theorem label_nat (h k : ℕ) (hk : h+k ≤ m) :
    ∑ i : Fin m, label h k i = 2*h+k := by
  have one (n : ℕ) (hn : n ≤ m) :
      ∑ i : Fin m, (if i.val < n then 1 else 0 : ℕ) = n := by
    have e := firstN hn
    rw [Prefix, sum_filter] at e
    exact_mod_cast e
  have eq (i : Fin m) : label h k i =
      (if i.val < h then 1 else 0) + (if i.val < h+k then 1 else 0) := by
    unfold label
    split_ifs <;> omega
  simp only [eq,sum_add_distrib,one _ hk, one h (by omega)]
  omega

theorem label_sq (h k : ℕ) (hk : h+k ≤ m) :
    ∑ i : Fin m, (label h k i : ℝ)^2 = (4*h+k : ℕ) := by
  have eq (i : Fin m) : (label h k i : ℝ)^2 =
      3 * (if i.val < h then 1 else 0) + (if i.val < h+k then 1 else 0) := by
    unfold label
    split_ifs <;> first | omega | norm_num
  simp only [eq,sum_add_distrib,← mul_sum,← sum_filter]
  rw [show (∑ i : Fin m with i.val < h, (1 : ℝ)) = h from firstN (by omega : h ≤ m),
    show (∑ i : Fin m with i.val < h+k, (1 : ℝ)) = (h+k : ℕ) from firstN hk]
  push_cast
  ring

theorem label_score (h k : ℕ) (a : Fin m → ℝ) :
    ∑ i, a i * (label h k i : ℝ) = Prefix a h + Prefix a (h+k) := by
  rw [Prefix, Prefix, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold label
  split_ifs <;> first | omega | (first | (norm_num; ring) | norm_num)

/-- If the product is positive, one only needs even k and d ≤ 144.
Outside this range the radial estimate with B = 12 suffices. -/
theorem finite_gaussian (a : Fin m → ℝ) (hn : ∑ i, a i ^ 2 = 1)
    (ha : ∀ i, 0 ≤ a i) (hs : Antitone a) {z D : ℝ} (hz : 0 ≤ z) (hz12 : z ≤ 12)
    (hsmall : ∀ i, z * a i < 5/2) (hD : D ≤ (12-z)^2)
    (hf : ∀ h k : ℕ, h+k ≤ m → k%2 = 0 → 4*h+k ≤ 144 →
      (∀ i, |z*a i - label h k i| ≤ 1/2) →
      D ≤ z^2 + ((4*h+k : ℕ) : ℝ) - 2*z*(Prefix a h + Prefix a (h+k))) :
    ∏ i, cos (π*(z*a i)) ≤ exp (-(π^2/2)*D) := by
  let v (i) := ⌊z*a i + 1/2⌋₊
  have hv : Antitone v := fun i j hij => Nat.floor_mono
    (add_le_add_left (mul_le_mul_of_nonneg_left (hs hij) hz) _)
  obtain ⟨h,k,hk,e⟩ := as_label v hv
    (fun i => (nearest (mul_nonneg hz (ha i))).2 (hsmall i))
  have ht (i) : |z*a i - (label h k i : ℝ)| ≤ 1/2 := by
    rw [← e]
    exact (nearest (mul_nonneg hz (ha i))).1
  by_cases hp : k%2 = 0
  · apply le_trans (le_abs_self _)
    by_cases hd : 4*h+k ≤ 144
    · apply prod_gaussian univ (k := label h k) (fun i _ => ht i)
      rw [distance_formula univ _ z hn, label_sq h k hk, label_score]
      exact hf h k hk hp hd ht
    · have hd' : (12:ℝ)^2 ≤ ∑ i : Fin m, (label h k i : ℝ)^2 := by
        rw [label_sq h k hk]
        exact_mod_cast (by omega : 12^2 ≤ 4*h+k)
      exact (prod_large univ hz hz12 hn (fun i _ => ht i) hd').trans
        (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hD (by
          exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by norm_num)))))
  · have ho : Odd (∑ i : Fin m, label h k i) := by
      rw [label_nat h k hk]
      exact ⟨h+k/2, by omega⟩
    exact (prod_nonpos_of_odd univ (fun i _ => ht i) ho).trans (exp_pos _).le

theorem tail_dist {z x T τ : ℝ} (hx : 0 ≤ x) (hT : x ≤ T)
    (hτ : 0 ≤ τ) (hz : τ ≤ z) (h : (τ+z)*T ≤ 1) (k : ℕ) :
    τ*x ≤ |z*x-k| := by
  rcases k with _|k
  · rw [Nat.cast_zero, sub_zero]
    exact (mul_le_mul_of_nonneg_right hz hx).trans (le_abs_self _)
  · have e := (mul_le_mul_of_nonneg_left hT (add_nonneg hτ (hτ.trans hz))).trans h
    rw [Nat.cast_succ]
    linarith only [e, neg_le_abs (z*x-((k : ℝ)+1)), Nat.cast_nonneg (α := ℝ) k]

theorem prod_tail (s : Finset (Fin m)) (a : Fin m → ℝ) {z T τ R : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hu : ∀ i ∈ s, a i ≤ T)
    (hτ : 0 ≤ τ) (hz : τ ≤ z) (h : (τ+z)*T ≤ 1)
    (he : R ≤ ∑ i ∈ s, a i^2) :
    |∏ i ∈ s, cos (π*(z*a i))| ≤ exp (-(π^2/2)*(τ^2*R)) := by
  let v (i) := ⌊z*a i + 1/2⌋₊
  apply prod_gaussian s (k := v) (fun i hi =>
    (nearest (mul_nonneg (hτ.trans hz) (ha i hi))).1)
  apply le_trans (mul_le_mul_of_nonneg_left he (sq_nonneg τ))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_pow, ← sq_abs (z*a i - (v i : ℝ))]
  exact pow_le_pow_left₀ (mul_nonneg hτ (ha i hi))
    (tail_dist (ha i hi) (hu i hi) hτ hz h (v i)) 2

end Fourier.Nearest
