import Disk13.Short

noncomputable section
namespace Disk13
open Real Finset

/-- Only scalar radii on this compact interval remain. -/
def CompactEstimate : Prop :=
  ∀ r : ℝ, 0.001 ≤ r → r ≤ 48 →
    (band r → avg (kernel (r:ℂ)) ≤ 0.0034) ∧
    (¬band r → avg (kernel (r:ℂ)) ≤ 0.0024)

theorem radial_of_compact (h : CompactEstimate) : RadialEstimate := by
  intro v hv hu
  rw [radial_only]
  by_cases b : ‖v‖ ≤ 0.001
  · have t := tiny_average _ hv b
    constructor <;> intro <;> linarith
  · exact h _ (le_of_not_ge b) hu

theorem thirteen_from_compact (h : CompactEstimate) (p : Cloud) (hp : Function.Injective p) :
    Covered p univ := thirteen_from_radial (radial_of_compact h) p hp

theorem chord_le (a b : ℝ) : ‖unitVec a - unitVec b‖ ≤ |a-b| := by
  have h := norm_difference (unitVec a) (unitVec b) (unit_norm b) 1
  rw [Complex.ofReal_one,one_mul,unit_norm] at h
  have s : scalar (unitVec b) (unitVec a) = cos (a-b) := by
    norm_num [scalar,unitVec,cos_sub,mul_comm,←Complex.ofReal_sin,←Complex.ofReal_cos]
  rw [s] at h
  nlinarith [one_sub_sq_div_two_le_cos (x:=a-b),sq_abs (a-b),abs_nonneg (a-b)]

def nearIndices : Finset Index :=
  Icc (-52:ℤ) 52 ×ˢ Icc (-52:ℤ) 52

theorem index_near (k : Index) (h : ‖lat k‖ ≤ 52) : k ∈ nearIndices := by
  have c := coeff_bound k
  have bounds (x y : ℝ) (h1 : x^2+y^2 ≤ ‖lat k‖^2) : -52 ≤ x ∧ x ≤ 52 := by
    constructor <;> nlinarith [norm_nonneg (lat k),sq_nonneg y]
  simp only [nearIndices,mem_product,mem_Icc]
  constructor
  · exact_mod_cast bounds k.1 k.2 c
  · exact_mod_cast bounds k.2 k.1 (by linarith)

end Disk13
