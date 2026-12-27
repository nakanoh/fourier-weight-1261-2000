module
public import Fourier.Phase1.MatchPairs

/-! First moments of the unmatched part and second moments of the paired part. -/
@[expose] public section
noncomputable section
namespace Fourier.Match
open Books.AnalysisOfBooleanFunctions Fourier.Blocks Finset
open scoped BigOperators
variable {n : ℕ}

def V (b : Fin n → ℝ) : ℝ := (∑ i,b i^2) - (∑ i,b i)^2 / n

lemma V_eq (b : Fin n → ℝ) :
    V b = ∑ i,(b i - (∑ j,b j)/(n:ℝ))^2 := by
  cases n with
  | zero => simp [V]
  | succ n =>
    unfold V
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

lemma V_nonneg (b : Fin n → ℝ) : 0 ≤ V b := by
  rw [V_eq]
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma mean_perm (b : Fin n → ℝ) (i : Fin n) :
    (𝔼 σ : Perm n, b (σ i)) = (∑ j,b j)/n := by
  have e (j : Fin n) : (𝔼 σ : Perm n, b (σ j)) = (𝔼 σ : Perm n, b (σ i)) := by
    apply Fintype.expect_equiv (Equiv.mulRight (Equiv.swap i j))
    intro σ
    change b (σ j) = b (σ (Equiv.swap i j i))
    rw [Equiv.swap_apply_left]
  have h : (n:ℝ)*(𝔼 σ : Perm n, b (σ i)) = ∑ j,b j := by
    calc
      _ = ∑ j : Fin n, 𝔼 σ : Perm n, b (σ j) := by simp [e]
      _ = 𝔼 σ : Perm n, ∑ j : Fin n, b (σ j) := (expect_sum_comm _ _ _).symm
      _ = _ := by
        simp only [Equiv.sum_comp, Fintype.expect_const]
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  exact (eq_div_iff hp.ne').mpr (by rw [mul_comm]; exact h)

lemma pair_mean (b : Fin n → ℝ) (i j : Fin n) (h : i ≠ j) :
    (𝔼 σ : Perm n, (b (σ i)-b (σ j))^2) = 2 * V b / ((n:ℝ)-1) := by
  let G := fun (a : Fin n) (σ : Perm n) => (b (σ i)-b (σ a))^2
  let v := 𝔼 σ, G j σ
  have hG (a : Fin n) : (𝔼 σ, G a σ) = v - if a = i then v else 0 := by
    by_cases e : a = i
    · simp [e,G]
    rw [ite_eq_right e,sub_zero]
    apply Fintype.expect_equiv (Equiv.mulRight (Equiv.swap j a))
    intro σ
    change (b (σ i)-b (σ a))^2 = (b (σ (Equiv.swap j a i))-b (σ (Equiv.swap j a j)))^2
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h (Ne.symm e)]
  have sumG (σ : Perm n) : (∑ a, G a σ) =
      (n:ℝ) * (b (σ i))^2 - 2 * b (σ i) * (∑ a,b a) + (∑ a,b a^2) := by
    unfold G
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, Equiv.sum_comp σ b,
      Equiv.sum_comp σ (fun a => b a ^ 2)]
  have hn : 1 < n := by omega
  have hp : (1:ℝ) < n := by exact_mod_cast hn
  have he : ((n:ℝ)-1)*v = 2*V b := by
    calc
      _ = ∑ a, 𝔼 σ, G a σ := by simp [hG, sum_sub_distrib, sub_mul]
      _ = 𝔼 σ, ∑ a, G a σ := (expect_sum_comm _ _ (fun σ a => G a σ)).symm
      _ = _ := by
        simp only [sumG, expect_add_distrib, expect_sub_distrib, ←expect_mul, ←mul_expect,
          Fintype.expect_const, mean_perm (fun a => b a^2) i, mean_perm b i]
        unfold V
        have hp' : (0:ℝ) < n := by linarith
        field_simp
        ring
  exact (eq_div_iff (sub_pos.mpr hp).ne').mpr (by rw [mul_comm]; exact he)

variable {x : Cube (Fin n)}

def ratio (x : Cube (Fin n)) := ((n:ℝ)-|signedSum x|)/((n:ℝ)-1)

lemma Pairs.mean_rest (P : Pairs x) (b : Fin n → ℝ) :
    (𝔼 σ, P.rest b σ) = signedSum x * (∑ i,b i)/n := by
  simp only [Pairs.rest, expect_sum_comm, ← expect_mul, mean_perm, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← P.extra]
  ring

lemma Pairs.mean_delta (P : Pairs x) (b : Fin n → ℝ) :
    (𝔼 σ, ∑ i,(P.delta b σ i)^2) = ratio x * V b := by
  rw [expect_sum_comm]
  have h (i : Fin P.d) : (𝔼 σ, (P.delta b σ i)^2) = 2 * V b / ((n:ℝ)-1) :=
    pair_mean b _ _ (by simp)
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,ratio]
  rw [← P.count]
  ring

lemma Pairs.delta_le (P : Pairs x) (b : Fin n → ℝ) (σ : Perm n) :
    (∑ i,(P.delta b σ i)^2) ≤ 2 * V b := by
  let c := (∑ i,b i)/(n:ℝ)
  let f := fun j => (b (σ (P.e j)) - c)^2
  have hf : V b = (∑ i, f (.inl (.inl i))) + (∑ i, f (.inl (.inr i))) +
      (∑ i, f (.inr i)) := by
    rw [V_eq, ← Equiv.sum_comp σ, ← P.e.sum_comp, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
  rw [hf]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sum_nonneg (fun i _ => sq_nonneg (b (σ (P.e (.inr i))) - c))))
    (by norm_num : (0:ℝ) ≤ 2))
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  unfold Pairs.delta f
  nlinarith only [sq_nonneg (b (σ (P.e (.inl (.inl i)))) + b (σ (P.e (.inl (.inr i)))) - 2*c)]

lemma Pairs.root_delta (P : Pairs x) (b : Fin n → ℝ) :
    (ratio x)^2 * V b / 2 ≤ (𝔼 σ, Real.sqrt (∑ i,(P.delta b σ i)^2))^2 := by
  let d := fun σ => ∑ i,(P.delta b σ i)^2
  have h (σ : Perm n) : d σ ≤ Real.sqrt (d σ) * Real.sqrt (2 * V b) := by
    rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul_of_nonneg_left (P.delta_le b σ) (sum_nonneg fun _ _ => sq_nonneg _)
  have he : (𝔼 σ, d σ) ≤ (𝔼 σ, Real.sqrt (d σ)) * Real.sqrt (2 * V b) := by
    rw [expect_mul]
    exact expect_le_expect fun i _ => h i
  have he' := pow_le_pow_left₀ (expect_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) he 2
  unfold d at he'
  rw [P.mean_delta, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two (V_nonneg b))] at he'
  rcases (V_nonneg b).eq_or_lt with hz|hv
  · rw [← hz,mul_zero,zero_div]
    exact sq_nonneg _
  · apply le_of_mul_le_mul_right _ hv
    linarith only [he']

end Fourier.Match
