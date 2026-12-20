import Disk13Calc
import Disk13.Examples

namespace Disk13.Fast
noncomputable def vec (v : V) : ℂ :=
  ((v.1:ℝ)/S : ℝ) + ((v.2:ℝ)/S : ℝ) * Complex.I

end Disk13.Fast
