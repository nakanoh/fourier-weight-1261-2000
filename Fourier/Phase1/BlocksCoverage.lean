module
public import Fourier.Phase1.BlocksData

/-! The exact domain of the threshold table, including the exception (2,2). -/
@[expose] public section
namespace Fourier.Blocks

def small (h k : Nat) : Bool :=
  decide (k % 2 = 0 ∧ 2 ≤ k ∧ 4*h + k ≤ 64 ∧
    (h = 0 → 6 ≤ k) ∧ (h = 2 → k ≠ 2))

def large (k : Nat) : Bool :=
  decide (66 ≤ k ∧ k ≤ 144 ∧ k % 2 = 0)

def domain : List (Nat × Nat) :=
  ((List.range 16).flatMap fun h =>
    ((List.range 65).filter (small h)).map (fun k => (h,k))) ++
  ((List.range 145).filter large).map fun k => (0,k)

def key (r : Row) := (r.h,r.k)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem keys : rows.map key = domain := by decide +kernel

theorem coverage (h k : Nat)
    (hk : (k % 2 = 0 ∧ 2 ≤ k ∧ 4*h + k ≤ 64 ∧
      (h = 0 → 6 ≤ k) ∧ (h = 2 → k ≠ 2)) ∨
      (h = 0 ∧ 66 ≤ k ∧ k ≤ 144 ∧ k % 2 = 0)) :
    ∃ r ∈ rows, r.h = h ∧ r.k = k ∧ r.check = true := by
  have hm : (h,k) ∈ domain := by
    unfold domain
    apply List.mem_append.mpr
    rcases hk with hs | ⟨rfl, hl⟩
    · left
      apply List.mem_flatMap.mpr
      refine ⟨h, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
      refine ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, rfl⟩
      exact decide_eq_true hs
    · right
      apply List.mem_map.mpr
      refine ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, rfl⟩
      exact decide_eq_true hl
  rw [← keys] at hm
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hm
  exact ⟨r, hr, congrArg Prod.fst he, congrArg Prod.snd he, checked hr⟩

/-- At k=2 the entire contrast bias can be absorbed by the
absolute first moment of the tie contrast. -/
theorem gap_two {r : Row} (hr : r ∈ rows) (hk : r.k = 2) : 0 ≤ r.gap := by
  have h : rows.all (fun a => decide (a.k = 2 → 0 ≤ a.gap)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r hr) hk

end Fourier.Blocks
