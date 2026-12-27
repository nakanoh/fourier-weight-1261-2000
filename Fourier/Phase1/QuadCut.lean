module
public import Fourier.Phase1.Quad
public import Fourier.Phase1.QuadScalar
public import Fourier.Phase1.BlockProjection
public import Fourier.Phase1.BlockMoment

@[expose] public section
noncomputable section
open Books.AnalysisOfBooleanFunctions
namespace Fourier.Quad
open Real Projection PairCut Cert Blocks

variable {n : ℕ}

def rest (a : Fin (n+4) → ℝ) : Fin (n+4) → ℝ :=
  fun i => a i - (if i.val < 2 then top a / 2 else if i.val < 4 then q a / 2 else 0)

theorem pair_rest (a b : Fin (n+4) → ℝ) :
    pair (rest a) (rest b) = pair a b - top a * top b / 2 - q a * q b / 2 := by
  unfold pair
  simp only [Fin.sum_univ_succ,rest, Fin.val_zero, Fin.val_succ, top, q]
  simp [show ∀ x : ℕ, ¬ x+1+1+1+1 < 4 from fun _ => by omega]
  ring

theorem top_prefix (a : Fin (n+4) → ℝ) : Prefix a 2 = top a := by
  rw [prefix_succ a (by omega : 1 < n+4), prefix_succ a (by omega : 0 < n+4),
    prefix_zero, zero_add]
  rfl

theorem four_prefix (a : Fin (n+4) → ℝ) : Prefix a 4 = top a + q a := by
  rw [prefix_succ a (by omega : 3 < n+4), prefix_succ a (by omega : 2 < n+4),
    top_prefix, add_assoc]
  rfl

theorem pair_form (a : Fin (n+4) → ℝ) (x : Cube (Fin (n+4))) :
    pair a (fun i => bit (x i)) = form a x := rfl

def alt (n : ℕ) : Cube (Fin (n+4)) :=
  fun i => if i.val = 1 ∨ i.val = 3 then 1 else 0

theorem delta_pos (a : Fin (n+4) → ℝ) (ha : ∀ x, form a x ≠ 0) :
    0 < pair (rest a) (rest a) := by
  let x := fun i => bit (alt n i)
  have h : top x = 0 ∧ q x = 0 := by
    simp only [x,alt,top,q,Fin.val_zero,Fin.val_succ]
    norm_num
  have he : pair (rest a) (rest x) ≠ 0 := by
    rw [pair_rest, h.1, h.2]
    simp only [mul_zero,zero_div,sub_zero]
    exact ha (alt n)
  have hc : pair (rest a) (rest x) ^2 ≤ pair (rest a) (rest a) * pair (rest x) (rest x) := by
    simpa only [pair,sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (rest a) (rest x)
  exact pos_of_mul_pos_left ((sq_pos_of_ne_zero he).trans_le hc) (pair_nonneg _)

theorem mark_pair (a : Fin (n+4) → ℝ) (l : ℕ) :
    pair (mark l) a = Prefix a l := by
  simp [pair, Prefix, mark, Finset.sum_filter]

theorem mark_F (k : ℕ) (hk : k ≤ n+4) :
    F (mark k : Fin (n+4) → ℝ) = (directMoment 0 k : ℝ) := by
  let r : Row := ⟨0,k,0,0⟩
  have e : mark k = vector r (n+4) := by funext i; simp [vector,mark,r]
  rw [e]
  exact vector_moment r (show 0+k ≤ n+4 by omega)

theorem caps (g : Cube (Fin (n+4)) → ℝ) (hs : ∀ x, |g x| = 1) :
    top (corr g) ≤ 1 ∧ top (corr g) + q (corr g) ≤ 3/2 := by
  have h (l : ℕ) (hl : l ≤ n+4) : Prefix (corr g) l ≤ (directMoment 0 l : ℝ) := by
    rw [← mark_pair, ← mark_F l hl]
    exact dual_bound g hs _
  have h2 := h 2 (by omega)
  have h4 := h 4 (by omega)
  rw [top_prefix, show directMoment 0 2 = 1 by decide +kernel] at h2
  rw [four_prefix, show directMoment 0 4 = 3/2 by decide +kernel] at h4
  exact ⟨by simpa using h2, by simpa using h4⟩

theorem gap4 (a : Fin (n+4) → ℝ) (hn : pair a a = 1) (ha : ∀ x, form a x ≠ 0) :
    (top a + q a)^2 < 4 := by
  have h := delta_pos a ha
  rw [pair_rest,hn] at h
  linarith only [h,sq_nonneg (top a - q a)]

theorem norm4 : pair (mark 4 : Fin (n+4) → ℝ) (mark 4) = 4 := by
  rw [mark_pair, four_prefix]
  simp only [mark,top,q,Fin.val_zero,Fin.val_succ]
  norm_num

theorem dom_contra (a b : Fin (n+4) → ℝ)
    (hp : top a < 591/500) (hl : 921/500 ≤ top a + q a)
    (hδ : 0 < pair (rest a) (rest a))
    (hd : 3 * √(pair (rest a) (rest a)) ≤ top a - q a)
    (hb : top b ≤ 1 ∧ top b + q b ≤ 3/2)
    (hs : top a/2 + q a/4 + 7/40 * √(pair (rest a) (rest a)) ≤ pair a b) :
    1261 / 2000 ≤ pair b b := by
  let d := √(pair (rest a) (rest a))
  have dh : 0 < d := Real.sqrt_pos.mpr hδ
  let R := pair (rest a) (rest b) / d
  apply dominant_cut (δ := d) (R := R) hp hl dh hd hb.1 hb.2
  · rw [show d * R = pair (rest a) (rest b) from mul_div_cancel₀ _ dh.ne', pair_rest]
    unfold d
    linarith only [hs]
  · have hc : pair (rest a) (rest b)^2 ≤ pair (rest a) (rest a) * pair (rest b) (rest b) := by
      simpa only [pair,sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (rest a) (rest b)
    have hR : R^2 ≤ pair (rest b) (rest b) := by
      unfold R
      rw [div_pow, show d^2 = pair (rest a) (rest a) from Real.sq_sqrt hδ.le,
        div_le_iff₀ hδ, mul_comm]
      exact hc
    rw [pair_rest] at hR
    linarith only [hR]

set_option maxHeartbeats 1200000 in
theorem cut4 (a : Fin (n+4) → ℝ) (g : Cube (Fin (n+4)) → ℝ)
    (h : Bad a g) (hp : top a < 591/500) : top a + q a < 921/500 := by
  let A := a 0
  let B := a (0 : Fin (n+3)).succ
  let C := a (0 : Fin (n+2)).succ.succ
  let D := a (0 : Fin (n+1)).succ.succ.succ
  let b := corr g
  let t := √(tailSq a)
  let δ := √(pair (rest a) (rest a))
  let σ := √(1 - (top a + q a)^2/4)
  have ha : pair a a = 1 := by simpa only [pair,sq] using h.unitSq
  have hlow : pair b b < 1261/2000 := by simpa only [pair,b,sq] using h.low
  have hF : pair a b = F a := by
    change ∑ i, a i * corr g i = _
    rw [dual_identity]
    exact Finset.expect_congr rfl (fun _ _ => h.aligns _)
  have hab : B ≤ A := h.sorted (show (0:Fin (n+4)) ≤ (0:Fin (n+3)).succ from Fin.zero_le _)
  have hbc : C ≤ B := h.sorted (show (0:Fin (n+3)).succ ≤ (0:Fin (n+2)).succ.succ from
    Fin.succ_le_succ_iff.mpr (Fin.zero_le _))
  have hcd : D ≤ C := h.sorted (show (0:Fin (n+2)).succ.succ ≤ (0:Fin (n+1)).succ.succ.succ from
    Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr (Fin.zero_le _)))
  have ht : 0 ≤ t := sqrt_nonneg _
  have hts : t^2 = tailSq a := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hu : A^2+B^2+C^2+D^2+t^2 = 1 := by
    rw [hts]
    have he := h.unitSq
    simp only [Fin.sum_univ_succ] at he
    unfold A B C D tailSq
    linarith only [he]
  have hδ := delta_pos a h.strict
  have hδ2 : δ^2 = 1 - (A+B)^2/2 - (C+D)^2/2 := by
    rw [show δ^2 = pair (rest a) (rest a) from Real.sq_sqrt hδ.le, pair_rest,ha]
    simp only [sq,top,q,A,B,C,D]
  have hgap := gap4 a ha h.strict
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by linarith only [hgap])
  have hσ2 : σ^2 = 1 - (A+B+(C+D))^2/4 := Real.sq_sqrt (by
    linarith only [hgap])
  have hm := lower a
  rw [← hts, show r a + s a = A-B+C-D by unfold A B C D r s; ring,
    show r a - s a = A-B-C+D by unfold A B C D r s; ring, ← hF] at hm
  change (A+B+(C+D))*3/8 + (z (t^2) (A+B-(C+D)) + z (t^2) (A-B+C-D) +
      z (t^2) (A-B-C+D))/8 ≤ pair a b at hm
  have hc := caps g h.signs
  rcases le_total (top a - q a) (3*δ) with hs|hd
  · have hh := quad_small hab hbc hcd ht hu hσ hσ2 hδ2 hs le_rfl le_rfl le_rfl
    apply four_cut a (mark 4) b (z₁ := 1) (z₂ := 1) (z₃ := 1) ha norm4
      (by rw [pair_comm,mark_pair,four_prefix]) hgap
      (by rw [mark_pair,four_prefix]; exact hc.2) (by norm_num) _ hlow
    change (A+B+(C+D))/4 * (3/2) + σ * (7071/10000/8 * (1+1+1)) ≤ _
    unfold z at hm
    linarith only [hm, hh]
  · by_contra! hl
    apply hlow.not_ge
    apply dom_contra a b hp hl hδ hd hc
    have hh := quad_dominant hu hδ2 le_rfl le_rfl le_rfl
    change (A+B)/2 + (C+D)/4 + 7/40*δ ≤ _
    unfold z at hm
    linarith only [hm, hh]

theorem prefix4 {m : ℕ} (a : Fin m → ℝ) (g : Cube (Fin m) → ℝ)
    (h : Bad a g) (hp : Prefix a 2 < 1182 / 1000) :
    Prefix a 4 < 1842 / 1000 := by
  have hd := h.dim
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ m from by omega)
  rw [top_prefix] at hp
  rw [four_prefix]
  linarith only [cut4 a g h (by linarith only [hp])]

end Fourier.Quad
