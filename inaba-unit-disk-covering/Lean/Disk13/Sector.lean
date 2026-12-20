import Disk13.LocalGeometry
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
noncomputable section
namespace Disk13
open MeasureTheory Real Finset Set Filter
open scoped ENNReal

/-- Angular domain of the sector whose outer side has real coordinate one. -/
def sector := Set.Icc (-(π/6)) (π/6)
def cap (x : ℝ) := (1 / cos x ^ 2 - 1) / 2
def sideArea := (2*√3 - π)/6

theorem H_sector (x : ℝ) (hx : x ∈ sector) :
    H x = 1/cos x ∧ 1 ≤ H x ∧ H x ≤ 2 := by
  have b : 1/2 < cos x := by
    have d : -(0.524:ℝ) ≤ x ∧ x ≤ 0.524 := by constructor <;> linarith [hx.1,hx.2,pi_lt_d20]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=x),d.1,d.2]
  have h : 0 < cos x := by linarith
  have m : 1 ≤ 1/cos x := (le_div_iff₀ h).mpr (by linarith [cos_le_one x])
  have n : 1/cos x ≤ 2 := (div_le_iff₀ h).mpr (by linarith)
  unfold H
  rw [min_eq_right n,max_eq_right (by linarith : 0 ≤ 1/cos x)]
  exact ⟨rfl,m,n⟩

theorem cap_area (x : ℝ) (hx : x ∈ sector) : cap x = (H x^2-1)/2 := by
  rw [(H_sector x hx).1,div_pow, one_pow,cap]

theorem cap_cont : ContinuousOn cap sector := by
  have c : ContinuousOn (fun x : ℝ => cos x ^ 2) sector := (continuous_cos.pow 2).continuousOn
  exact ((continuousOn_const.div c fun x hx =>
    pow_ne_zero _ (cos_pos_of_mem_Ioo (sector_mem hx)).ne').sub continuousOn_const).div_const _

theorem cap_integral : (∫ t in sector, cap t) = sideArea := by
  have le : -(π/6) ≤ π/6 := by linarith [pi_pos]
  have der (x) (hx : x ∈ Set.uIcc (-(π/6)) (π/6)) :
      HasDerivAt (fun t => (tan t-t)/2) (cap x) x := by
    rw [Set.uIcc_of_le le] at hx
    exact ((hasDerivAt_tan (cos_pos_of_mem_Ioo (sector_mem hx)).ne').sub
      (hasDerivAt_id' x)).div_const 2
  have ic : IntervalIntegrable cap volume (-(π/6)) (π/6) :=
    (show ContinuousOn cap (Set.uIcc (-(π/6)) (π/6)) by
      rw [Set.uIcc_of_le le]; exact cap_cont).intervalIntegrable
  rw [sector, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt der ic, tan_neg,tan_pi_div_six,sideArea]
  have e : 1/√3 = √3/3 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [e]
  ring

theorem measurable_losses (p : Cloud) (s : Finset Idx) (i : Idx) : Measurable (losses p s i) := by
  by_cases h : (s.erase i).Nonempty
  · let f := fun j => rayLoss (p j-p i)
    have e : losses p s i = (s.erase i).sup' h f := by
      funext z
      simp [losses,h,Finset.sup'_apply,f]
    rw [e]
    exact Finset.measurable_sup' h (f:=f) fun j _ => measurable_ray _
  · simp [show losses p s i = (fun _ => (0:ℝ)) by funext z; simp [losses,h]]

theorem loss_range (p : Cloud) (s : Finset Idx) (i : Idx) (a t : ℝ) (ht : t ∈ sector) :
    0 ≤ losses p s i (a,t) ∧ losses p s i (a,t) ≤ cap t := by
  have hh := (H_sector t ht).2.1
  have c : 0 ≤ cap t := by rw [cap_area t ht]; nlinarith
  unfold losses
  split
  · rename_i h
    obtain ⟨j,_,eq⟩ := Finset.exists_mem_eq_sup' h (fun j => rayLoss (p j-p i) (a,t))
    rw [eq]
    refine ⟨(ray_bounds _ _).1, max_le c ?_⟩
    have nn : 0 ≤ min (radius (p j-p i) (a,t)) (H t) :=
      le_min (radius_nonneg _ _) (by linarith)
    have e := min_le_right (radius (p j-p i) (a,t)) (H t)
    rw [cap_area t ht]
    dsimp
    nlinarith
  · exact ⟨le_rfl,c⟩

theorem measurable_H : Measurable H :=
  measurable_const.max (measurable_const.min (measurable_const.div Real.measurable_cos))
end Disk13
