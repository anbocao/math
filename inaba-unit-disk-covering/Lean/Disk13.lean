import Disk13.Complete
import Disk13.FiniteCover
import Disk13Results

/-! Covering all point sets of cardinality at most thirteen. The only
computations evaluated by native_decide are in Disk13Results. -/
namespace Disk13

theorem core_estimate : CoreEstimate :=
  Fast.core_sound Fast.tiny_checked Fast.window_checked Fast.ordinary_checked

theorem radial_estimate : RadialEstimate :=
  radial_of_compact (compact_of_core core_estimate)

theorem thirteen (p : Cloud) (hp : Function.Injective p) : Covered p Finset.univ :=
  thirteen_from_core core_estimate p hp

/-- Every point is strictly inside a disk and distinct centers are strictly
more than two units apart. In particular even the boundaries are disjoint. -/
theorem cover_at_most_thirteen (P : Finset ℂ) (hp : P.card ≤ 13) :
    ∃ C : Finset ℂ, C.card ≤ P.card ∧ (∀ x ∈ P, ∃ c ∈ C, dist x c < 1) ∧
      (∀ c ∈ C, ∀ d ∈ C, c ≠ d → 2 < dist c d) :=
  finite_strict_of_thirteen thirteen P hp

theorem disjoint_closed_disks (P : Finset ℂ) (hp : P.card ≤ 13) :
    ∃ C : Finset ℂ, C.card ≤ P.card ∧
      (∀ x ∈ P, ∃ c ∈ C, x ∈ Metric.closedBall c 1) ∧
      (C : Set ℂ).PairwiseDisjoint (fun c => Metric.closedBall c 1) :=
  closed_of_thirteen thirteen P hp

end Disk13

#print Disk13.CoreEstimate
#print Disk13.Covered
#check Disk13.Fast.core_sound
#print axioms Disk13.Fast.core_sound
#check Disk13.core_estimate
#print axioms Disk13.core_estimate
#check Disk13.radial_estimate
#print axioms Disk13.radial_estimate
#check Disk13.thirteen
#print axioms Disk13.thirteen
#check Disk13.cover_at_most_thirteen
#print axioms Disk13.cover_at_most_thirteen
#check Disk13.disjoint_closed_disks
#print axioms Disk13.disjoint_closed_disks
