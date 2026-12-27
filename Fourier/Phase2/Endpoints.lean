module
public import Fourier.Phase2.Values
public import Fourier.Phase2.Slice0
public import Fourier.Phase2.Slice1
public import Fourier.Phase2.Slice2
public import Fourier.Phase2.Slice3

@[expose] public section
namespace Fourier.Grid
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096

theorem combine {P : Nat → Bool} {a b c d : Nat}
    (l : ∀ m, a ≤ m → m < b → P m = true)
    (r : ∀ m, c ≤ m → m < d → P m = true) (h : b = c) :
    ∀ m, a ≤ m → m < d → P m = true := by
  intro m ha hd
  by_cases e : m < b
  · exact l m ha e
  · exact r m (by omega) hd

theorem correct_all : ∀ m, 0 ≤ m → m < 16001 → correct m = true :=
  (combine (combine (combine (combine (combine (checks_spec _ _ _ lut0)
    (checks_spec _ _ _ lut500) rfl)
    (combine (checks_spec _ _ _ lut1000)
    (checks_spec _ _ _ lut1500) rfl) rfl)
    (combine (combine (checks_spec _ _ _ lut2000)
    (checks_spec _ _ _ lut2500) rfl)
    (combine (checks_spec _ _ _ lut3000)
    (checks_spec _ _ _ lut3500) rfl) rfl) rfl)
    (combine (combine (combine (checks_spec _ _ _ lut4000)
    (checks_spec _ _ _ lut4500) rfl)
    (combine (checks_spec _ _ _ lut5000)
    (checks_spec _ _ _ lut5500) rfl) rfl)
    (combine (combine (checks_spec _ _ _ lut6000)
    (checks_spec _ _ _ lut6500) rfl)
    (combine (checks_spec _ _ _ lut7000)
    (checks_spec _ _ _ lut7500) rfl) rfl) rfl) rfl)
    (combine (combine (combine (combine (checks_spec _ _ _ lut8000)
    (checks_spec _ _ _ lut8500) rfl)
    (combine (checks_spec _ _ _ lut9000)
    (checks_spec _ _ _ lut9500) rfl) rfl)
    (combine (combine (checks_spec _ _ _ lut10000)
    (checks_spec _ _ _ lut10500) rfl)
    (combine (checks_spec _ _ _ lut11000)
    (checks_spec _ _ _ lut11500) rfl) rfl) rfl)
    (combine (combine (combine (checks_spec _ _ _ lut12000)
    (checks_spec _ _ _ lut12500) rfl)
    (combine (checks_spec _ _ _ lut13000)
    (checks_spec _ _ _ lut13500) rfl) rfl)
    (combine (combine (checks_spec _ _ _ lut14000)
    (checks_spec _ _ _ lut14500) rfl)
    (combine (checks_spec _ _ _ lut15000)
    (combine (checks_spec _ _ _ lut15500)
    (checks_spec _ _ _ lut16000) rfl) rfl) rfl) rfl) rfl) rfl)

theorem fast_all : ∀ m, 0 ≤ m → m < 16001 → fastEndpoint m = true :=
  (combine (combine (combine (combine (combine (combine (combine (checks_spec _ _ _ grid0)
    (checks_spec _ _ _ grid125) rfl)
    (combine (checks_spec _ _ _ grid250)
    (checks_spec _ _ _ grid375) rfl) rfl)
    (combine (combine (checks_spec _ _ _ grid500)
    (checks_spec _ _ _ grid625) rfl)
    (combine (checks_spec _ _ _ grid750)
    (checks_spec _ _ _ grid875) rfl) rfl) rfl)
    (combine (combine (combine (checks_spec _ _ _ grid1000)
    (checks_spec _ _ _ grid1125) rfl)
    (combine (checks_spec _ _ _ grid1250)
    (checks_spec _ _ _ grid1375) rfl) rfl)
    (combine (combine (checks_spec _ _ _ grid1500)
    (checks_spec _ _ _ grid1625) rfl)
    (combine (checks_spec _ _ _ grid1750)
    (checks_spec _ _ _ grid1875) rfl) rfl) rfl) rfl)
    (combine (combine (combine (combine (checks_spec _ _ _ grid2000)
    (checks_spec _ _ _ grid2125) rfl)
    (combine (checks_spec _ _ _ grid2250)
    (checks_spec _ _ _ grid2375) rfl) rfl)
    (combine (combine (checks_spec _ _ _ grid2500)
    (checks_spec _ _ _ grid2625) rfl)
    (combine (checks_spec _ _ _ grid2750)
    (checks_spec _ _ _ grid2875) rfl) rfl) rfl)
    (combine (combine (combine (checks_spec _ _ _ grid3000)
    (checks_spec _ _ _ grid3125) rfl)
    (combine (checks_spec _ _ _ grid3250)
    (checks_spec _ _ _ grid3375) rfl) rfl)
    (combine (combine (checks_spec _ _ _ grid3500)
    (checks_spec _ _ _ grid3625) rfl)
    (combine (checks_spec _ _ _ grid3750)
    (checks_spec _ _ _ grid3875) rfl) rfl) rfl) rfl) rfl)
    (combine (combine (combine (combine (combine (checks_spec _ _ _ grid4000)
    (checks_spec _ _ _ grid4125) rfl)
    (combine (checks_spec _ _ _ grid4250)
    (checks_spec _ _ _ grid4375) rfl) rfl)
    (combine (combine (checks_spec _ _ _ grid4500)
    (checks_spec _ _ _ grid4625) rfl)
    (combine (checks_spec _ _ _ grid4750)
    (checks_spec _ _ _ grid4875) rfl) rfl) rfl)
    (combine (combine (combine (checks_spec _ _ _ grid5000)
    (checks_spec _ _ _ grid5125) rfl)
    (combine (checks_spec _ _ _ grid5250)
    (checks_spec _ _ _ grid5375) rfl) rfl)
    (combine (combine (checks_spec _ _ _ grid5500)
    (checks_spec _ _ _ grid5625) rfl)
    (combine (checks_spec _ _ _ grid5750)
    (checks_spec _ _ _ grid5875) rfl) rfl) rfl) rfl)
    (combine (combine (combine (combine (checks_spec _ _ _ grid6000)
    (checks_spec _ _ _ grid6125) rfl)
    (combine (checks_spec _ _ _ grid6250)
    (checks_spec _ _ _ grid6375) rfl) rfl)
    (combine (combine (checks_spec _ _ _ grid6500)
    (checks_spec _ _ _ grid6625) rfl)
    (combine (checks_spec _ _ _ grid6750)
    (checks_spec _ _ _ grid6875) rfl) rfl) rfl)
    (combine (combine (combine (checks_spec _ _ _ grid7000)
    (checks_spec _ _ _ grid7125) rfl)
    (combine (checks_spec _ _ _ grid7250)
    (checks_spec _ _ _ grid7375) rfl) rfl)
    (combine (combine (checks_spec _ _ _ grid7500)
    (checks_spec _ _ _ grid7625) rfl)
    (combine (checks_spec _ _ _ grid7750)
    (checks_spec _ _ _ grid7875) rfl) rfl) rfl) rfl) rfl) rfl)
    (combine (combine (combine (combine (combine (combine (checks_spec _ _ _ grid8000)
    (checks_spec _ _ _ grid8125) rfl)
    (combine (checks_spec _ _ _ grid8250)
    (checks_spec _ _ _ grid8375) rfl) rfl)
    (combine (combine (checks_spec _ _ _ grid8500)
    (checks_spec _ _ _ grid8625) rfl)
    (combine (checks_spec _ _ _ grid8750)
    (checks_spec _ _ _ grid8875) rfl) rfl) rfl)
    (combine (combine (combine (checks_spec _ _ _ grid9000)
    (checks_spec _ _ _ grid9125) rfl)
    (combine (checks_spec _ _ _ grid9250)
    (checks_spec _ _ _ grid9375) rfl) rfl)
    (combine (combine (checks_spec _ _ _ grid9500)
    (checks_spec _ _ _ grid9625) rfl)
    (combine (checks_spec _ _ _ grid9750)
    (checks_spec _ _ _ grid9875) rfl) rfl) rfl) rfl)
    (combine (combine (combine (combine (checks_spec _ _ _ grid10000)
    (checks_spec _ _ _ grid10125) rfl)
    (combine (checks_spec _ _ _ grid10250)
    (checks_spec _ _ _ grid10375) rfl) rfl)
    (combine (combine (checks_spec _ _ _ grid10500)
    (checks_spec _ _ _ grid10625) rfl)
    (combine (checks_spec _ _ _ grid10750)
    (checks_spec _ _ _ grid10875) rfl) rfl) rfl)
    (combine (combine (combine (checks_spec _ _ _ grid11000)
    (checks_spec _ _ _ grid11125) rfl)
    (combine (checks_spec _ _ _ grid11250)
    (checks_spec _ _ _ grid11375) rfl) rfl)
    (combine (combine (checks_spec _ _ _ grid11500)
    (checks_spec _ _ _ grid11625) rfl)
    (combine (checks_spec _ _ _ grid11750)
    (checks_spec _ _ _ grid11875) rfl) rfl) rfl) rfl) rfl)
    (combine (combine (combine (combine (combine (checks_spec _ _ _ grid12000)
    (checks_spec _ _ _ grid12125) rfl)
    (combine (checks_spec _ _ _ grid12250)
    (checks_spec _ _ _ grid12375) rfl) rfl)
    (combine (combine (checks_spec _ _ _ grid12500)
    (checks_spec _ _ _ grid12625) rfl)
    (combine (checks_spec _ _ _ grid12750)
    (checks_spec _ _ _ grid12875) rfl) rfl) rfl)
    (combine (combine (combine (checks_spec _ _ _ grid13000)
    (checks_spec _ _ _ grid13125) rfl)
    (combine (checks_spec _ _ _ grid13250)
    (checks_spec _ _ _ grid13375) rfl) rfl)
    (combine (combine (checks_spec _ _ _ grid13500)
    (checks_spec _ _ _ grid13625) rfl)
    (combine (checks_spec _ _ _ grid13750)
    (checks_spec _ _ _ grid13875) rfl) rfl) rfl) rfl)
    (combine (combine (combine (combine (checks_spec _ _ _ grid14000)
    (checks_spec _ _ _ grid14125) rfl)
    (combine (checks_spec _ _ _ grid14250)
    (checks_spec _ _ _ grid14375) rfl) rfl)
    (combine (combine (checks_spec _ _ _ grid14500)
    (checks_spec _ _ _ grid14625) rfl)
    (combine (checks_spec _ _ _ grid14750)
    (checks_spec _ _ _ grid14875) rfl) rfl) rfl)
    (combine (combine (combine (checks_spec _ _ _ grid15000)
    (checks_spec _ _ _ grid15125) rfl)
    (combine (checks_spec _ _ _ grid15250)
    (checks_spec _ _ _ grid15375) rfl) rfl)
    (combine (combine (checks_spec _ _ _ grid15500)
    (checks_spec _ _ _ grid15625) rfl)
    (combine (checks_spec _ _ _ grid15750)
    (combine (checks_spec _ _ _ grid15875)
    (checks_spec _ _ _ grid16000) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl)


theorem fast_eq (n : Nat) : fast n = loss n := by
  let t := min (n%32000) (32000-n%32000)
  have h : t ≤ 16000 := by unfold t; omega
  have e : readLoss t = loss t := eq_of_beq (correct_all t (Nat.zero_le _) (by omega))
  have u : t%32000 = t := Nat.mod_eq_of_lt (by omega)
  have v : min t (32000-t) = t := Nat.min_eq_left (by omega)
  change readLoss t = _
  rw [e]
  unfold loss
  simp only [u,v]
  rfl

theorem totals (m : Nat) (cs : List Nat) (j : Nat) : fastTotal m cs j = total m cs j := by
  induction cs generalizing j with
  | nil => rfl
  | cons c cs ih => rw [fastTotal, total, fast_eq, ih]

theorem endpoints (m : Nat) (hm : m ≤ 16000) : endpoint m = true := by
  have h := fast_all m (Nat.zero_le _) (by omega)
  rw [fastEndpoint, totals] at h
  exact h

end Fourier.Grid
