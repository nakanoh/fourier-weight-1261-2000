module
public import Fourier.Phase2.Table
@[expose] public section
namespace Fourier.Grid
set_option maxHeartbeats 100000000
set_option maxRecDepth 4096
theorem grid0 : checks fastEndpoint 0 125 = true := by decide +kernel
theorem grid125 : checks fastEndpoint 125 125 = true := by decide +kernel
theorem grid250 : checks fastEndpoint 250 125 = true := by decide +kernel
theorem grid375 : checks fastEndpoint 375 125 = true := by decide +kernel
theorem grid500 : checks fastEndpoint 500 125 = true := by decide +kernel
theorem grid625 : checks fastEndpoint 625 125 = true := by decide +kernel
theorem grid750 : checks fastEndpoint 750 125 = true := by decide +kernel
theorem grid875 : checks fastEndpoint 875 125 = true := by decide +kernel
theorem grid1000 : checks fastEndpoint 1000 125 = true := by decide +kernel
theorem grid1125 : checks fastEndpoint 1125 125 = true := by decide +kernel
theorem grid1250 : checks fastEndpoint 1250 125 = true := by decide +kernel
theorem grid1375 : checks fastEndpoint 1375 125 = true := by decide +kernel
theorem grid1500 : checks fastEndpoint 1500 125 = true := by decide +kernel
theorem grid1625 : checks fastEndpoint 1625 125 = true := by decide +kernel
theorem grid1750 : checks fastEndpoint 1750 125 = true := by decide +kernel
theorem grid1875 : checks fastEndpoint 1875 125 = true := by decide +kernel
theorem grid2000 : checks fastEndpoint 2000 125 = true := by decide +kernel
theorem grid2125 : checks fastEndpoint 2125 125 = true := by decide +kernel
theorem grid2250 : checks fastEndpoint 2250 125 = true := by decide +kernel
theorem grid2375 : checks fastEndpoint 2375 125 = true := by decide +kernel
theorem grid2500 : checks fastEndpoint 2500 125 = true := by decide +kernel
theorem grid2625 : checks fastEndpoint 2625 125 = true := by decide +kernel
theorem grid2750 : checks fastEndpoint 2750 125 = true := by decide +kernel
theorem grid2875 : checks fastEndpoint 2875 125 = true := by decide +kernel
theorem grid3000 : checks fastEndpoint 3000 125 = true := by decide +kernel
theorem grid3125 : checks fastEndpoint 3125 125 = true := by decide +kernel
theorem grid3250 : checks fastEndpoint 3250 125 = true := by decide +kernel
theorem grid3375 : checks fastEndpoint 3375 125 = true := by decide +kernel
theorem grid3500 : checks fastEndpoint 3500 125 = true := by decide +kernel
theorem grid3625 : checks fastEndpoint 3625 125 = true := by decide +kernel
theorem grid3750 : checks fastEndpoint 3750 125 = true := by decide +kernel
theorem grid3875 : checks fastEndpoint 3875 125 = true := by decide +kernel
end Fourier.Grid
