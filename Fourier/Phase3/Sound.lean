module
public import Fourier.Phase3.Sweep

/-! Correctness of the finite product certificates at each selected frequency. -/
@[expose] public section
namespace Fourier.Batch
open Finset Real Cert
variable {m : ℕ}

theorem gauss_sound (R : ℕ) :
    100000000 * exp (-(π^2/2)*((R:ℝ)/10000000000)) ≤ (gauss R:ℝ) := by
  have h := Sharp.rounded_exp R 10000000000 (by decide)
  rw [Nat.cast_ofNat] at h
  apply le_trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 100000000))
  unfold gauss
  apply le_trans _ (Fixed.up_div _ 100000000 (by decide))
  rw [Fixed.scale, Nat.cast_ofNat, Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem scaled_distance (j R : ℕ) (hj : j ≤ 60) (hr : 25*R ≤ (60-j)^2*10000000000) :
    (R:ℝ)/10000000000 ≤ (12 - (j:ℝ)/5)^2 := by
  have h : 25*(R:ℝ) ≤ ((60-j:ℕ):ℝ)^2*10000000000 := by exact_mod_cast hr
  rw [Nat.cast_sub hj,Nat.cast_ofNat] at h
  linarith only [h]

theorem scaled_head (a : Fin m → ℝ) (s : Ready a) (b : Box) (hb : InBox a b)
    (j : ℕ) (hj : j*b.hi 0 < 12500000) (i : Fin m) : (j:ℝ)/5*a i < 5/2 := by
  let f : Fin m := ⟨0,by have := s.hm; omega⟩
  have h₀ : 1000000 * a f ≤ (b.hi 0:ℝ) := (hb f).2
  have h₁ : 1000000 * a i ≤ (b.hi 0:ℝ) := by
    linarith only [h₀,s.hs (show f ≤ i from Nat.zero_le _)]
  have h₂ : (j:ℝ)*b.hi 0 < 12500000 := by exact_mod_cast hj
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) j)]

theorem zero_digit (a : Fin m → ℝ) (j : ℕ) :
    0 ≤ 100000000 * (1 - ∏ i,cos (Poly.freq j * a i)) := by
  refine mul_nonneg (by norm_num) (sub_nonneg.mpr ?_)
  refine (le_abs_self _).trans ?_
  rw [abs_prod]
  refine le_trans (b := ∏ _i : Fin m,(1:ℝ)) ?_ (by simp)
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_cos_le_one _)

theorem digit_of_bound {d B : ℕ} (h : d + B ≤ 100000000) {p : ℝ}
    (hp : 100000000*p ≤ (B:ℝ)) : (d:ℝ) ≤ 100000000*(1-p) := by
  have e : (d:ℝ) + B ≤ 100000000 := by exact_mod_cast h
  linarith only [e,hp]


theorem near_sound (a : Fin m → ℝ) (s : Ready a) (b : Box) (hb : InBox a b)
    (n j R hints hl hu ll lu dl du : ℕ) (hm : n < m)
    (ht : near b n j R hints hl hu ll lu dl du = true) :
    100000000 * (∏ i, cos (Poly.freq j * a i)) ≤ (gauss R:ℝ) := by
  simp only [near,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨hj,htop⟩,hg⟩,hw⟩,hr⟩,hsw⟩ := ht
  have hf (i : Fin m) : Poly.freq j * a i = π * ((j:ℝ)/5 * a i) := by
    unfold Poly.freq; ring
  simp only [hf]
  apply le_trans _ (gauss_sound R)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hmono {x y : ℝ} (h : x ≤ y) : exp (-(π^2/2)*y) ≤ exp (-(π^2/2)*x) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by exact neg_nonpos.mpr (by positivity)))
  by_contra! hp
  have hz : (j:ℝ)/5 ≤ 12 := by
    linarith only [show (j:ℝ) ≤ 60 by exact_mod_cast hj]
  obtain ⟨h,k,hlbl,hd,hupp⟩ := Nearest.bounded_label a s.hn s.ha s.hs (by positivity) hz
    (scaled_head a s b hb j htop) ((hmono (scaled_distance j R hj hg)).trans_lt hp)
  have hbad : ((j:ℝ)/5)^2 + ((4*h+k:ℕ):ℝ) - 2*((j:ℝ)/5)*(Prefix a h + Prefix a (h+k)) <
      (R:ℝ)/10000000000 := by
    by_contra! hle
    exact hp.not_ge (hupp.trans (hmono hle))
  exact hbad.not_ge (sweep_sound a s b hb n j R hints hl hu ll lu dl du h k hm hd hlbl.parity
    (Window.sound a s.hm b hb h k j hl hu ll lu hlbl hd hw)
    (Radial.sound a s.hn h k j R dl du hlbl.fits hr hbad) hsw)

theorem test_sound (a : Fin m → ℝ) (s : Ready a) (b : Box) (hb : InBox a b)
    (n j d w : ℕ) (hm : n < m) (ht : test b n j d w = true) :
    (d:ℝ) ≤ 100000000 * (1 - ∏ i,cos (Poly.freq j * a i)) := by
  by_cases hd : d = 0
  · rw [hd,Nat.cast_zero]
    exact zero_digit a j
  simp only [test,Bool.cond_eq_ite,Nat.ble_eq,Nat.le_zero,ite_eq_right hd] at ht
  split at ht
  · exact digit_of_bound (Nat.le_of_ble_eq_true ht)
      (Sharp.bound_sound a s.hn s.ha s.hs b hb n j hm)
  · obtain ⟨hp,hg⟩ := Bool.and_eq_true_iff.mp ht
    exact digit_of_bound (Nat.le_of_ble_eq_true hp)
      (near_sound a s b hb n j _ _ _ _ _ _ _ _ hm hg)

theorem run_sound (a : Fin m → ℝ) (s : Ready a) (b : Box) (hb : InBox a b)
    (n j v : ℕ) (hm : n < m) (cs ws : List ℕ)
    (hl : ws.length = cs.length) (ht : run b n j v ws = true) :
    Poly.ValidDigits a cs j v := by
  induction cs generalizing ws j v with
  | nil => trivial
  | cons c cs ih =>
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      rw [run,Bool.and_eq_true] at ht
      rw [Poly.ValidDigits]
      exact ⟨test_sound a s b hb n j _ _ hm ht.1,ih _ _ _ hl ht.2⟩

theorem verify_sound (a : Fin m → ℝ) (s : Ready a) (p : Item) (ws : List ℕ)
    (ht : verify p ws = true) (hb : InBox a p.box) : Poly.ValidDigits a (coeffs p.row) 1 p.v := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ht
  obtain ⟨⟨hn,he⟩,hr⟩ := ht
  exact run_sound a s p.box hb p.n 1 p.v (by have := s.hm; omega) _ _ he hr

theorem batch_sound (a : Fin m → ℝ) (s : Ready a) (ps : List Item) (ws : List (List ℕ))
    (ht : batch ps ws = true) :
    ∀ p ∈ ps, InBox a p.box → Poly.ValidDigits a (coeffs p.row) 1 p.v := by
  induction ps generalizing ws with
  | nil => simp
  | cons p ps ih =>
    cases ws with
    | nil => simp [batch] at ht
    | cons w ws =>
      rw [batch,Bool.and_eq_true] at ht
      intro q hq
      rcases List.mem_cons.mp hq with h|h
      · subst q
        exact verify_sound a s p w ht.1
      · exact ih ws ht.2 q h

end Fourier.Batch
