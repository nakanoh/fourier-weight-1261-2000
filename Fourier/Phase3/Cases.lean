module
public import Fourier.Phase3.Item
public import Fourier.Phase3.Inventory

/-! Convert the tree to packed leaf items. A proof about each listed item
applies to the original real box. The last upper endpoint bounds its whole tail. -/
@[expose] public section
namespace Fourier.Batch
open Fourier.Cert

def packFrom (f : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f start + 1048576 * packFrom f (start+1) n

def entry (b : Box) (row v : ℕ) : Item :=
  ⟨packFrom b.lo 0 b.depth, packFrom b.hi 0 (b.depth+1), b.depth, row, v⟩

def gather : Tree → Table → Box → List Item
  | .leaf, .useRow n v, b => [entry b n v]
  | .fork c t l r, .branch p q, b =>
      gather l p (b.left c t) ++ gather r q (b.right c t)
  | _, _, _ => []

theorem unpack (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 800000) (start n i : ℕ) (hi : i < n) :
    (packFrom f start n >>> (20*i)) % 1048576 = f (start+i) := by
  induction i generalizing start n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have h : f start < 1048576 := by have := hf start; omega
      simp only [packFrom,Nat.mul_zero,Nat.shiftRight_zero,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h,Nat.add_zero]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h : f start < 1048576 := by have := hf start; omega
      rw [packFrom,show 20*(i+1) = 20 + 20*i by omega,Nat.shiftRight_add,
        Nat.shiftRight_eq_div_pow _ 20, show 2^20 = 1048576 by decide,
        Nat.add_mul_div_left _ _ (by decide : 0 < 1048576), Nat.div_eq_of_lt h,Nat.zero_add,
        ih (start+1) n (by omega)]
      congr 1
      omega

theorem entry_box {m : ℕ} (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : Antitone a)
    (b : Box) (hhi : ∀ i, b.hi i ≤ 800000) (hlo : ∀ i, b.lo i ≤ 800000)
    (hd : b.depth < m) (row v : ℕ) (hb : InBox a b) : InBox a (entry b row v).box := by
  intro i
  change ((if i.val < b.depth then (packFrom b.lo 0 b.depth >>> (20*i.val)) % 1048576
    else 0 : ℕ) : ℝ) ≤ 1000000 * a i ∧ 1000000 * a i ≤
      (((packFrom b.hi 0 (b.depth+1) >>> (20 * min i.val b.depth)) % 1048576 : ℕ) : ℝ)
  constructor
  · by_cases hi : i.val < b.depth
    · rw [ite_eq_left hi,unpack b.lo hlo _ _ _ hi,Nat.zero_add]
      exact (hb i).1
    · rw [ite_eq_right hi,Nat.cast_zero]
      exact mul_nonneg (by norm_num) (ha i)
  · rw [unpack b.hi hhi _ _ _ (by omega),Nat.zero_add]
    let j : Fin m := ⟨min i.val b.depth, (Nat.min_le_right _ _).trans_lt hd⟩
    have hj : j ≤ i := Nat.min_le_left i.val b.depth
    exact (mul_le_mul_of_nonneg_left (hs hj) (by norm_num : (0:ℝ) ≤ 1000000)).trans (hb j).2

theorem valid_to_remaining {m : ℕ} (a : Fin m → ℝ) (b : Box) (n : ℕ)
    (cs : List ℕ) (j v : ℕ) (h : Poly.ValidDigits a cs j v) :
    BoxBound.Remaining a b n cs j v := by
  induction cs generalizing j v with
  | nil => trivial
  | cons c cs ih =>
    rw [Poly.ValidDigits] at h
    rw [BoxBound.Remaining]
    exact ⟨fun _ => h.1,ih _ _ h.2⟩

theorem gather_sound {m : ℕ} (a : Fin m → ℝ) (hm : 144 ≤ m) (ha : ∀ i,0 ≤ a i)
    (hs : Antitone a) (t : Tree) (w : Table) (b : Box) (hw : wellFormed t b.depth = true)
    (hc : check t w b = true) (hhi : ∀ i, b.hi i ≤ 800000) (hlo : ∀ i, b.lo i ≤ 800000)
    (H : ∀ p ∈ gather t w b, InBox a p.box → Poly.ValidDigits a (coeffs p.row) 1 p.v) :
    Each (unverified a) t w b := by
  induction t generalizing w b with
  | leaf =>
    cases w with
    | skip => trivial
    | branch => simp [check] at hc
    | useRow n v =>
      intro hb
      have hd := wellFormed_depth .leaf b.depth hw
      exact valid_to_remaining a b _ _ _ _ (H (entry b n v) (by simp [gather])
        (entry_box a ha hs b hhi hlo (by omega) n v hb))
  | fork c t l r il ir =>
    cases w with
    | skip => simp [check] at hc
    | useRow => simp [check] at hc
    | branch p q =>
      rw [Each]
      rw [gather] at H
      simp only [wellFormed,Bool.and_eq_true,decide_eq_true_eq] at hw
      rw [check,Bool.and_eq_true] at hc
      constructor
      · refine il _ _ hw.1.2 hc.1 ?_ hlo (fun x hx => H x (List.mem_append_left _ hx))
        intro i
        simp only [Box.left]
        split
        · exact (Nat.min_le_left _ _).trans (hhi i)
        exact hhi i
      · refine ir _ _ hw.2 hc.2 hhi ?_ (fun x hx => H x (List.mem_append_right _ hx))
        intro i
        simp only [Box.right]
        split
        · exact max_le (hlo i) hw.1.1.2.le
        exact hlo i

end Fourier.Batch
