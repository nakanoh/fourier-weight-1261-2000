module
public import Fourier.Phase2.Grid
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Decoding the simultaneous integer test

Every column groups seven coefficients in radix 10^21. The positive
Taylor terms give a uniform bound on the factor multiplying this column.
The mass of each row then rules out any carry into a neighboring row.
-/

@[expose] public section
namespace Fourier.Grid
open Fourier.Poly

/-- Dropping the subtracted terms is sufficient for bounding the digits. -/
def positive12 (p : ℕ) : ℕ :=
  (479001600 * denom^12 * p^0 +
   479001600 * denom^12 * p^0 +
   19958400 * denom^8 * p^4 +
   11880 * denom^4 * p^8 +
   1 * denom^0 * p^12) * scale / (479001600 * denom^12) + 1

def positive18 (p : ℕ) : ℕ :=
  (3201186852864000 * denom^16 * p^2 +
   8892185702400 * denom^12 * p^6 +
   1764322560 * denom^8 * p^10 +
   73440 * denom^4 * p^14 +
   1 * denom^0 * p^18) * scale / (6402373705728000 * denom^18) + 1

theorem loss12_upper {p : ℕ} (hp : p ≤ 8000 * 314159265358) :
    loss12 p ≤ 30000000000 := by
  apply Nat.le_trans (m := positive12 (8000 * 314159265358)) _ (by decide +kernel)
  unfold loss12 positive12
  apply Nat.add_le_add_right
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_right
  apply Nat.le_trans (Nat.sub_le _ _)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))

theorem loss18_upper {p : ℕ} (hp : p ≤ 8000 * 314159265360) :
    loss18 p ≤ 30000000000 := by
  apply Nat.le_trans (m := positive18 (8000 * 314159265360)) _ (by decide +kernel)
  unfold loss18 positive18
  apply Nat.add_le_add_right
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_right
  apply Nat.le_trans (Nat.sub_le _ _)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))

theorem loss_upper (m : ℕ) : loss m ≤ 30000000000 := by
  unfold loss
  dsimp only
  split
  · rename_i ht
    exact loss18_upper (Nat.mul_le_mul_right _ ht)
  · rename_i ht
    apply loss12_upper
    apply Nat.mul_le_mul_right
    omega

theorem total_upper (m : ℕ) (cs : List ℕ) (j : ℕ) :
    total m cs j ≤ cs.sum * 30000000000 := by
  induction cs generalizing j with
  | nil => simp [total]
  | cons c cs ih =>
    rw [total, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (loss_upper _)) (ih _)

theorem no_carry (m : ℕ) (cs : List ℕ) (hc : cs ∈ weights) :
    total m cs 1 < radix := by
  have hm : cs.sum ≤ 2500000000 := of_decide_eq_true (List.all_eq_true.mp total_mass cs hc)
  exact Nat.lt_of_le_of_lt
    (Nat.le_trans (total_upper m cs 1) (Nat.mul_le_mul_right _ hm)) (by decide +kernel)

theorem total_spec (m : ℕ) (cs : List ℕ) (j : ℕ) :
    total m cs j = ∑ i : Fin cs.length, cs.get i * loss ((i.val+j)*m) := by
  induction cs generalizing j with
  | nil => simp [total]
  | cons c cs ih =>
    rw [total, ih]
    change _ = ∑ i : Fin (cs.length+1), (c :: cs).get i * loss ((i.val+j)*m)
    rw [Fin.sum_univ_succ]
    simp only [List.get_cons_zero, Fin.val_zero, Nat.zero_add, List.get_cons_succ',
      Fin.val_succ, Nat.succ_add, Nat.mul_comm j m]
    rfl

theorem padded_total (m : ℕ) (cs : List ℕ) (n j : ℕ) (hlen : cs.length ≤ n) :
    total m ((List.range n).map (fun i => cs[i]?.getD 0)) j = total m cs j := by
  induction n generalizing cs j with
  | zero =>
    have hc : cs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    simp [hc]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    cases cs with
    | nil =>
      have h := ih [] (j+1) (Nat.zero_le _)
      simpa only [Function.comp_def, List.getElem?_nil, Option.getD_none, total,
        Nat.zero_mul, Nat.zero_add] using h
    | cons c cs =>
      have h : cs.length ≤ n := Nat.succ_le_succ_iff.mp hlen
      simp only [Function.comp_def, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, total]
      rw [ih cs (j+1) h]

theorem column_total (m : ℕ) (cs : List ℕ) (rows : List (List ℕ)) (indices : List ℕ) (j : ℕ) :
    total m (indices.map (fun i => column i (cs :: rows))) j =
    total m (indices.map (fun i => cs[i]?.getD 0)) j +
    radix * total m (indices.map (fun i => column i rows)) j := by
  induction indices generalizing j with
  | nil => simp [total]
  | cons i indices ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, total, total, total, ih, column, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    exact Nat.add_add_add_comm _ _ _ _

def packedTotal (m : ℕ) (rows : List (List ℕ)) :=
  total m ((List.range 60).map (fun i => column i rows)) 1

theorem packed_cons (m : ℕ) (cs : List ℕ) (rows : List (List ℕ)) (hc : cs ∈ weights) :
    packedTotal m (cs :: rows) = total m cs 1 + radix * packedTotal m rows := by
  have hdeg : weights.all (fun xs => xs.length ≤ 60) = true := by decide +kernel
  have hlen : cs.length ≤ 60 := of_decide_eq_true (List.all_eq_true.mp hdeg cs hc)
  unfold packedTotal
  rw [column_total, padded_total m cs 60 1 hlen]

theorem test_rows (m bound : ℕ) (rows : List (List ℕ))
    (hrows : ∀ xs ∈ rows, xs ∈ weights)
    (h : test bound (packedTotal m rows) rows.length = true)
    (cs : List ℕ) (hc : cs ∈ rows) : total m cs 1 ≤ bound := by
  induction rows with
  | nil => simp at hc
  | cons xs rest ih =>
    have hx := hrows xs List.mem_cons_self
    have hg := no_carry m xs hx
    rw [packed_cons m xs rest hx, List.length_cons, test, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hg, Nat.add_mul_div_left _ _ (by decide : 0 < radix),
      Nat.div_eq_of_lt hg, Nat.zero_add, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hc with rfl | hrest
    · exact of_decide_eq_true h.1
    · exact ih (fun ys hy => hrows ys (List.mem_cons_of_mem _ hy)) h.2 hrest

/-- Each endpoint check certifies an individual weighted sum for every row. -/
theorem unpack (m : ℕ) (h : endpoint m = true) (cs : List ℕ) (hc : cs ∈ weights) :
    (∑ i : Fin cs.length, cs.get i * loss ((i.val+1)*m)) ≤ (m*312500 + 100)*scale := by
  rw [← total_spec]
  unfold endpoint at h
  rw [packed_correct] at h
  exact test_rows m _ weights (fun _ hmem => hmem) h cs hc

end Fourier.Grid
