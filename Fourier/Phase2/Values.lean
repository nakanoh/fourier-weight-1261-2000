module
public import Fourier.Phase2.Table
@[expose] public section
namespace Fourier.Grid
set_option maxHeartbeats 100000000
set_option maxRecDepth 4096
theorem lut0 : checks correct 0 500 = true := by decide +kernel
theorem lut500 : checks correct 500 500 = true := by decide +kernel
theorem lut1000 : checks correct 1000 500 = true := by decide +kernel
theorem lut1500 : checks correct 1500 500 = true := by decide +kernel
theorem lut2000 : checks correct 2000 500 = true := by decide +kernel
theorem lut2500 : checks correct 2500 500 = true := by decide +kernel
theorem lut3000 : checks correct 3000 500 = true := by decide +kernel
theorem lut3500 : checks correct 3500 500 = true := by decide +kernel
theorem lut4000 : checks correct 4000 500 = true := by decide +kernel
theorem lut4500 : checks correct 4500 500 = true := by decide +kernel
theorem lut5000 : checks correct 5000 500 = true := by decide +kernel
theorem lut5500 : checks correct 5500 500 = true := by decide +kernel
theorem lut6000 : checks correct 6000 500 = true := by decide +kernel
theorem lut6500 : checks correct 6500 500 = true := by decide +kernel
theorem lut7000 : checks correct 7000 500 = true := by decide +kernel
theorem lut7500 : checks correct 7500 500 = true := by decide +kernel
theorem lut8000 : checks correct 8000 500 = true := by decide +kernel
theorem lut8500 : checks correct 8500 500 = true := by decide +kernel
theorem lut9000 : checks correct 9000 500 = true := by decide +kernel
theorem lut9500 : checks correct 9500 500 = true := by decide +kernel
theorem lut10000 : checks correct 10000 500 = true := by decide +kernel
theorem lut10500 : checks correct 10500 500 = true := by decide +kernel
theorem lut11000 : checks correct 11000 500 = true := by decide +kernel
theorem lut11500 : checks correct 11500 500 = true := by decide +kernel
theorem lut12000 : checks correct 12000 500 = true := by decide +kernel
theorem lut12500 : checks correct 12500 500 = true := by decide +kernel
theorem lut13000 : checks correct 13000 500 = true := by decide +kernel
theorem lut13500 : checks correct 13500 500 = true := by decide +kernel
theorem lut14000 : checks correct 14000 500 = true := by decide +kernel
theorem lut14500 : checks correct 14500 500 = true := by decide +kernel
theorem lut15000 : checks correct 15000 500 = true := by decide +kernel
theorem lut15500 : checks correct 15500 500 = true := by decide +kernel
theorem lut16000 : checks correct 16000 1 = true := by decide +kernel
end Fourier.Grid
