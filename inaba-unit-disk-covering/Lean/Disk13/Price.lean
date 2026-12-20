import Disk13.Geometry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
namespace Disk13
open MeasureTheory Real intervalIntegral

def price (x : ℝ) := min (1/50) (tan x ^ 2 / 2)
def stopAngle := arctan (1/5)
theorem stop_range : 0 ≤ stopAngle ∧ stopAngle ≤ π/6 := by
  have h : stopAngle ≤ 1/5 := by
    have k := Real.le_tan (Real.arctan_nonneg.mpr (show (0:ℝ) ≤ 1/5 by norm_num))
      (Real.arctan_lt_pi_div_two _)
    rw [Real.tan_arctan] at k
    exact k
  exact ⟨arctan_nonneg.mpr (by norm_num), by linarith [Real.pi_gt_d20]⟩

theorem sector_mem {x : ℝ} (hx : x ∈ Set.Icc (-(π/6)) (π/6)) :
    x ∈ Set.Ioo (-(π/2)) (π/2) := by
  constructor <;> linarith [hx.1,hx.2,pi_pos]

theorem continuous_price : ContinuousOn price (Set.Icc (-(π/6)) (π/6)) := by
  have ht : ContinuousOn tan (Set.Icc (-(π/6)) (π/6)) :=
    continuousOn_tan.mono fun _ h => (cos_pos_of_mem_Ioo (sector_mem h)).ne'
  exact continuousOn_const.inf ((ht.pow 2).div_const 2)

theorem price_int (a b : ℝ) (ha : -(π/6) ≤ a) (hb : b ≤ π/6) (hab : a ≤ b) :
    IntervalIntegrable price volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact continuous_price.mono (Set.Icc_subset_Icc ha hb)

theorem first_part :
    (∫ x in 0..stopAngle, price x) = (1/5-stopAngle)/2 := by
  obtain ⟨ha,hb⟩ := stop_range
  have der (x) (hx : x ∈ Set.uIcc 0 stopAngle) :
      HasDerivAt (fun t => (tan t-t)/2) (price x) x := by
    rw [Set.uIcc_of_le ha] at hx
    have xm := sector_mem (x:=x) ⟨by linarith [hx.1,pi_pos],hx.2.trans hb⟩
    have am := sector_mem (x:=stopAngle) ⟨by linarith [pi_pos],hb⟩
    have t := strictMonoOn_tan.monotoneOn xm am hx.2
    rw [stopAngle,tan_arctan] at t
    have nn := tan_nonneg_of_nonneg_of_le_pi_div_two hx.1 (le_of_lt xm.2)
    have hc := (cos_pos_of_mem_Ioo xm).ne'
    have id : price x = (1/cos x^2 - 1)/2 := by
      rw [price,min_eq_right (by nlinarith : tan x^2/2 ≤ 1/50),tan_eq_sin_div_cos]
      field_simp
      nlinarith [sin_sq_add_cos_sq x]
    rw [id]
    exact ((hasDerivAt_tan hc).sub (hasDerivAt_id' x)).div_const 2
  rw [integral_eq_sub_of_hasDerivAt der (price_int _ _ (by linarith [pi_pos]) hb ha)]
  simp [stopAngle]

theorem last_part :
    (∫ x in stopAngle..π/6, price x) = (π/6-stopAngle)*(1/50) := by
  obtain ⟨ha,hb⟩ := stop_range
  have eq : Set.EqOn price (fun _ => (1/50:ℝ)) (Set.uIcc stopAngle (π/6)) := by
    rw [Set.uIcc_of_le hb]
    intro x hx
    have xm := sector_mem (x:=x) ⟨by linarith [hx.1,pi_pos],hx.2⟩
    have am := sector_mem (x:=stopAngle) ⟨by linarith [pi_pos],hb⟩
    have t := strictMonoOn_tan.monotoneOn am xm hx.1
    rw [stopAngle,tan_arctan] at t
    exact min_eq_left (by nlinarith : (1:ℝ)/50 ≤ tan x^2/2)
  rw [integral_congr eq,intervalIntegral.integral_const,smul_eq_mul]

theorem sector_price :
    6 * (∫ x in -(π/6)..π/6, price x) = priceTotal := by
  obtain ⟨ha,hb⟩ := stop_range
  have n : -(π/6) ≤ (0:ℝ) := by linarith [pi_pos]
  have r : (0:ℝ) ≤ π/6 := by linarith [pi_pos]
  have h := integral_add_adjacent_intervals (price_int _ _ n hb ha)
    (price_int _ _ (n.trans ha) le_rfl hb)
  rw [first_part,last_part] at h
  have e := intervalIntegral.integral_comp_neg (a:=0) (b:=π/6) price
  simp only [price,tan_neg,neg_sq,neg_zero] at e
  change (∫ x in 0..π/6, price x) = (∫ x in -(π/6)..0, price x) at e
  rw [←integral_add_adjacent_intervals (price_int _ _ le_rfl r n) (price_int _ _ n le_rfl r),
    ←e,←h]
  unfold priceTotal stopAngle
  ring

/-- Rotation α and signed sector angle θ. The factor 3/π accounts for the six
sectors and division by the total measure 2π of rotations. -/
def angles : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioc 0 (2*π))).prod (volume.restrict (Set.Ioc (-(π/6)) (π/6)))
def avg (f : ℝ × ℝ → ℝ) : ℝ := (3/π) * ∫ z, f z ∂angles

theorem price_integrable : Integrable (fun z => price z.2) angles := by
  have h : IntegrableOn price (Set.Ioc (-(π/6)) (π/6)) volume :=
    continuous_price.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  exact Integrable.comp_snd h _

theorem avg_price : avg (fun z => price z.2) = priceTotal := by
  unfold avg angles
  rw [integral_prod _ price_integrable]
  rw [←intervalIntegral.integral_of_le (by linarith [pi_pos] : (0:ℝ) ≤ 2*π)]
  dsimp only
  rw [intervalIntegral.integral_const,smul_eq_mul]
  rw [←intervalIntegral.integral_of_le (by linarith [pi_pos] : -(π/6) ≤ π/6)]
  rw [←sector_price]
  field_simp
  ring
end Disk13
