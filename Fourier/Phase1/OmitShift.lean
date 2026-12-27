module
public import Fourier.Phase1.OmitCount
public import Fourier.Phase1.BalancedCut

/-!
# Shifted slice lower bound

Each pair of signs marking the majority can be removed to leave a balanced
slice. Summing its estimate over all such ordered pairs and applying the
projection inequality gives the claimed ellipsoid in the shifted slice.
-/
@[expose] public section
noncomputable section
namespace Fourier.Omit
open Books.AnalysisOfBooleanFunctions Fourier.Blocks Finset Real
open scoped BigOperators
variable {k n N : ℕ}

def centered (c : Fin k → ℝ) (σ : ZMod 2) (i : Fin k) :=
  -bit σ * (c i - (∑ j,c j)/k)

theorem centered_zero (hk : 0 < k) (c : Fin k → ℝ) (σ : ZMod 2) :
    ∑ i, centered c σ i = 0 := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  simp only [centered,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_div_cancel₀ _ hk'.ne',sub_self,mul_zero]

theorem cen_shift (hk : 0 < k) (c : Fin k → ℝ) (σ : ZMod 2) (a : ℝ) :
    cen (fun i => -bit σ * (c i-a)) = cen c := by
  have h : (-bit σ)^2 = 1 := by rw [neg_sq,sq,bit_mul]
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have expand (x : ℝ) : (x-a)^2 = x^2-2*a*x+a^2 := by ring
  simp only [cen, mul_pow, h, one_mul, expand, sum_add_distrib, sum_sub_distrib,
    ← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

theorem centered_sq (hk : 0 < k) (c : Fin k → ℝ) (σ : ZMod 2) :
    ∑ i, (centered c σ i)^2 = cen c := by
  have h : cen (centered c σ) = cen c := cen_shift hk c σ _
  simpa only [cen, centered_zero hk c σ, zero_pow (by decide : 2 ≠ 0), zero_div,sub_zero]
    using h

theorem rest_cen (hk : 0 < N) (c : Fin (N+2) → ℝ) (σ : ZMod 2)
    (i j : Fin (N+2)) (h : i ≠ j) :
    cen (c ∘ rest i j h) = variance (centered c σ) i j := by
  let b := centered c σ
  have he : cen (b ∘ rest i j h) = cen (c ∘ rest i j h) :=
    cen_shift hk (c ∘ rest i j h) σ _
  have hsum : (∑ l, b (rest i j h l)) = -(b i+b j) := by
    have hz : ∑ l, b l = 0 := centered_zero (by omega) _ _
    rw [sum_rest i j h] at hz
    linarith only [hz]
  rw [← he]
  change cen (b ∘ rest i j h) = variance b i j
  rw [cen,variance,sum_rest i j h (fun l => b l^2)]
  simp only [Function.comp_apply,hsum,neg_sq,Nat.cast_add,Nat.cast_ofNat,add_sub_cancel_right]
  ring

def displacement (c : Fin k → ℝ) (s : ℝ) (σ : ZMod 2) :=
  s + 2 * bit σ * (∑ i,c i) / k

def lengthAt (b : Fin k → ℝ) (H T : ℝ) (i j : Fin k) :=
  √(((k:ℝ)-2)*(k-4)/(k-3)^2 * variance b i j + (H-(b i+b j))^2 + T)

def balancedMass (k : ℕ) :=
  𝔼 x : Cube (Fin k), if signedSum x = 0 then (1:ℝ) else 0

def tailValue (c : Fin k → ℝ) (t : Fin n → ℝ) (s : ℝ) (x : Cube (Fin k)) :=
  𝔼 z, |s + form c x + form t z|

theorem one_pair (hb : BalancedBound) (hk : 4 ≤ N) (he : N%2=0)
    (c : Fin (N+2) → ℝ) (t : Fin n → ℝ) (s : ℝ) (σ : ZMod 2)
    (i j : Fin (N+2)) (h : i ≠ j) :
    balancedMass N / √2 *
      lengthAt (centered c σ) (displacement c s σ) (∑ i, t i ^ 2) i j ≤
      𝔼 y : Cube (Fin N), if signedSum y = 0 then
        tailValue c t s (insertPair i j h σ y) else 0 := by
  let r := rest i j h
  let a := s + (c i+c j)*bit σ
  have hd : displacement c s σ - (centered c σ i+centered c σ j) = a := by
    unfold displacement centered a
    ring
  have e₁ : ((↑(N+2:ℕ):ℝ)-2)*((↑(N+2:ℕ):ℝ)-4)/((↑(N+2:ℕ):ℝ)-3)^2 =
      (N:ℝ)*(N-2)/(N-1)^2 := by push_cast; ring
  have e₂ : ((N:ℝ)*(N-2)/(N-1)^2 * cen (c ∘ r) + a^2 + ∑ l, t l^2)/2 =
      (N:ℝ)*(N-2)/(2*(N-1)^2) * cen (c ∘ r) + ((∑ l,t l^2)+a^2)/2 := by
    rw [← div_div]
    ring
  rw [lengthAt,hd,e₁,← rest_cen (by omega) c σ i j h,div_mul_eq_mul_div, mul_div_assoc,
    ← Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2),e₂]
  refine (hb (by omega : 2 ≤ N) he (c ∘ r) t a).trans ?_
  rw [← univ_product_univ,expect_product]
  apply expect_le_expect
  intro y _
  by_cases hy : signedSum y = 0
  · simp only [ite_eq_left hy,tailValue,form_insertPair]
    apply expect_le_expect
    intro z _
    unfold a r
    rw [add_assoc s]
  · simp [hy]

theorem transfer (σ : ZMod 2) (g : Cube (Fin (N+2)) → ℝ) (f : Fin (N+2) → Fin (N+2) → ℝ)
    (v : ℝ)
    (havg : v ≤ total f / (((N:ℝ)+2)*(N+2-1)))
    (hpt : ∀ i j (h : i ≠ j), balancedMass N / √2 * f i j ≤
      𝔼 y : Cube (Fin N), if signedSum y = 0 then g (insertPair i j h σ y) else 0) :
    (𝔼 x : Cube (Fin (N+2)), if signedSum x = 2*bit σ then (1:ℝ) else 0) * (v / √2) ≤
      𝔼 x, if signedSum x = 2*bit σ then g x else 0 := by
  have hp : 0 < ((N:ℝ)+2)*((N:ℝ)+2-1) := by
    rw [show ((N:ℝ)+2-1) = (N:ℝ)+1 by ring]
    positivity
  have hz : 0 ≤ balancedMass N := by
    apply expect_nonneg
    intro i _
    split <;> norm_num
  have hsum : (∑ i : Fin (N+2), ∑ j : Fin (N+2),
      if _ : i = j then 0 else (𝔼 y : Cube (Fin N), if signedSum y = 0 then (1:ℝ) else 0)) =
      ((N:ℝ)+2)*((N:ℝ)+2-1)*balancedMass N := by
    simpa only [total,Nat.cast_add,Nat.cast_ofNat,balancedMass,dite_eq_ite] using
      total_const (k:=N+2) (balancedMass N)
  have hmean := mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mp havg)
    (div_nonneg hz (by positivity : (0:ℝ) ≤ √2))
  have hc := count N σ (fun _ => 1)
  rw [hsum] at hc
  apply le_of_mul_le_mul_left _ (by positivity :
    (0:ℝ) < (((N:ℝ)+2)+2)/2*(((N:ℝ)+2)/2))
  rw [← mul_assoc,hc,count]
  calc
    _ = (balancedMass N / √2 * (v * (((N:ℝ)+2)*(N+2-1))))/4 := by ring
    _ ≤ (balancedMass N / √2 * total f)/4 := div_le_div_of_nonneg_right hmean (by norm_num)
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [total,mul_sum]
      apply sum_le_sum
      intro i _
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      by_cases h : i = j
      · simp [h]
      simp only [ite_eq_right h,dite_eq_right h]
      exact hpt i j h

theorem shifted (hb : Blocks.BalancedBound) {k n : ℕ} (hk : 6 ≤ k) (he : k%2=0)
    (c : Fin k → ℝ) (t : Fin n → ℝ) (s : ℝ) (σ : ZMod 2) :
    (𝔼 y : Cube (Fin k), if Blocks.signedSum y = 2 * bit σ then (1:ℝ) else 0) *
      Real.sqrt ((alpha k ^2 * Blocks.cen c + ((k:ℝ)-2)/k*(s + 2*bit σ*(∑ i,c i)/k)^2 +
      (∑ i,t i^2))/2) ≤
    𝔼 y : Cube (Fin k), if Blocks.signedSum y = 2*bit σ then 𝔼 z, |s + form c y + form t z| else 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
  let b := centered c σ
  let H := displacement c s σ
  let T := ∑ i,t i^2
  have hm := omit_two hk b (centered_zero (by omega) c σ) H T
    (sum_nonneg fun _ _ => sq_nonneg _)
  have ee : (∑ i, b i ^ 2) = cen c := centered_sq (by omega) c σ
  rw [ee] at hm
  rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2)]
  apply transfer σ (tailValue c t s) (lengthAt b H T) _
  · rw [show (↑m+2:ℝ) = ((m+2:ℕ):ℝ) by push_cast; rfl]
    exact hm
  · exact one_pair hb (by omega) (by omega) c t s σ

end Fourier.Omit
