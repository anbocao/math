import Disk13Calc

namespace Disk13.Fast
theorem tiny_checked : region 6000 14 240000 = true := by native_decide
theorem window_checked : region 1940000 120 340000 = true := by native_decide
theorem ordinary_checked : ordinary 100 12 = true := by native_decide
end Disk13.Fast
