module
public import Fourier.Phase1.MatchNorm

/-! The two fixed-sum slices and a free tail. -/
@[expose] public section
noncomputable section
namespace Fourier.Match
open Books.AnalysisOfBooleanFunctions Fourier.Blocks Finset
open scoped BigOperators

theorem jensen_prod {ι κ : Type} [Fintype ι] [Fintype κ] (x y z w : ι → κ → ℝ) :
    Real.sqrt ((𝔼 i, 𝔼 j, x i j)^2 + (𝔼 i, 𝔼 j, y i j)^2 +
      (𝔼 i, 𝔼 j, z i j)^2 + (𝔼 i, 𝔼 j, w i j)^2) ≤
      𝔼 i, 𝔼 j, Real.sqrt ((x i j)^2 + (y i j)^2 + (z i j)^2 + (w i j)^2) := by
  apply (jensen4 (fun i => 𝔼 j, x i j) (fun i => 𝔼 j, y i j)
    (fun i => 𝔼 j, z i j) (fun i => 𝔼 j, w i j)).trans
  exact expect_le_expect fun i _ => jensen4 (x i) (y i) (z i) (w i)

theorem jensen_half {ι κ : Type} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (x : ι → ℝ) (y : κ → ℝ) (z : ℝ) (w : ι → κ → ℝ) :
    Real.sqrt (((𝔼 i, x i)^2 + (𝔼 j, y j)^2 + z^2 + (𝔼 i, 𝔼 j, w i j)^2)/2) ≤
      𝔼 i, 𝔼 j, Real.sqrt (((x i)^2 + (y j)^2 + z^2 + (w i j)^2)/2) := by
  have h := jensen_prod (fun i _ => x i) (fun _ j => y j) (fun _ _ => z) w
  simp only [Fintype.expect_const] at h
  have e (a b c d : ℝ) : Real.sqrt ((a^2+b^2+c^2+d^2)/2) = Real.sqrt (a^2+b^2+c^2+d^2) / Real.sqrt 2 := Real.sqrt_div (by positivity) _
  simp only [e, ← expect_div]
  exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

variable {h k n : ℕ}

/-- The simultaneous pairing construction. A zero or singleton block is allowed. -/
theorem matched (b : Fin h → ℝ) (c : Fin k → ℝ) (t : Fin n → ℝ)
    (x : Cube (Fin h)) (y : Cube (Fin k)) :
    Real.sqrt (ratio x ^ 2 * V b / 4 + ratio y ^ 2 * V c / 4 +
      (∑ i,t i^2)/2 + (signedSum x * (∑ i,b i)/h + signedSum y * (∑ i,c i)/k)^2/2) ≤
      𝔼 σ : Perm h, 𝔼 τ : Perm k, 𝔼 z,
        |form b (x ∘ σ.symm) + form c (y ∘ τ.symm) + form t z| := by
  obtain ⟨P⟩ := pairs_exist x
  obtain ⟨Q⟩ := pairs_exist y
  have H := jensen_half
    (fun σ => Real.sqrt (∑ i,(P.delta b σ i)^2))
    (fun τ => Real.sqrt (∑ i,(Q.delta c τ i)^2))
    (Real.sqrt (∑ i,t i^2)) (fun σ τ => P.rest b σ + Q.rest c τ)
  simp only [Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg (t i)),
    Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg (P.delta b _ i)),
    Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg (Q.delta c _ i)),
    expect_add_distrib,Fintype.expect_const,P.mean_rest,Q.mean_rest] at H
  refine le_trans ?_ (H.trans ?_)
  · apply Real.sqrt_le_sqrt
    linarith only [P.root_delta b, Q.root_delta c]
  rw [P.distribution b (fun v => 𝔼 τ : Perm k, 𝔼 z, |v + form c (y ∘ τ.symm) + form t z|)]
  apply expect_le_expect
  intro σ _
  rw [expect_comm (univ : Finset (Cube (Fin P.d))) (univ : Finset (Perm k))]
  have e (u : Cube (Fin P.d)) := Q.distribution c (fun v =>
    𝔼 z, |form (P.delta b σ) u + P.rest b σ + v + form t z|)
  have E := expect_congr (s := univ) rfl (fun u _ => e u)
  rw [expect_comm (univ : Finset (Cube (Fin P.d))) (univ : Finset (Perm k))] at E
  rw [E,expect_comm (univ : Finset (Cube (Fin P.d))) (univ : Finset (Perm k))]
  apply expect_le_expect
  intro τ _
  refine (three_blocks (P.delta b σ) (Q.delta c τ) t (P.rest b σ + Q.rest c τ)).trans_eq ?_
  apply expect_congr rfl
  intro u _
  apply expect_congr rfl
  intro v _
  apply expect_congr rfl
  intro z _
  congr 1
  ring

end Fourier.Match
