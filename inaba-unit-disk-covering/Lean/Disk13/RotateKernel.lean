import Disk13.ShortGeometry
noncomputable section
namespace Disk13
open MeasureTheory Real

def integralRow (v : ℂ) (a : ℝ) : ℝ :=
  ∫ t in sector, kernel v (a,t)

theorem avg_as_rows (v : ℂ) : avg (kernel v) = (3/π) * ∫ a in turnRange, integralRow v a := by
  rw [avg,angles,integral_prod _ (kernel_integrable v)]
  unfold turnRange integralRow sector
  simp_rw [integral_Icc_eq_integral_Ioc]

theorem row_integrable (v : ℂ) (a : ℝ) : IntegrableOn (fun t => kernel v (a,t)) sector volume := by
  have mt : Measurable tan := by
    rw [show tan = fun x => sin x / cos x from funext tan_eq_sin_div_cos]
    exact Real.measurable_sin.div Real.measurable_cos
  have mp : Measurable (fun z : Ang => price z.2) :=
    measurable_const.min (((mt.comp measurable_snd).pow_const 2).div measurable_const)
  have md := mp.sub (measurable_ray v)
  have mk : Measurable (kernel v) :=
    Measurable.ite (measurableSet_le measurable_const (measurable_radius v))
      (md.max (md.div measurable_const)) measurable_const
  unfold sector
  exact Integrable.of_bound (mk.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    2 (Filter.Eventually.of_forall fun t => kernel_bounds v (a,t))

theorem rows_integrable (v : ℂ) : IntegrableOn (integralRow v) turnRange volume := by
  have h := (kernel_integrable v).integral_prod_left
  unfold integralRow sector
  simp_rw [integral_Icc_eq_integral_Ioc]
  exact h

theorem kernel_shift (v : ℂ) (a b t : ℝ) :
    kernel (unitVec b * v) (a,t) = kernel v (a+b,t) := by
  simp only [kernel,rayLoss,radius,unit_add,mul_assoc]

theorem rows_periodic (v : ℂ) : Function.Periodic (integralRow v) (2*π) := by
  intro a
  have e (t : ℝ) : kernel v (a+2*π,t) = kernel v (a,t) := by
    simp only [kernel,rayLoss,radius,unit_period]
  unfold integralRow
  simp_rw [e]

theorem averaged_rotation (v : ℂ) (b : ℝ) :
    avg (kernel (unitVec b * v)) = avg (kernel v) := by
  have eq : integralRow (unitVec b*v) = fun a => integralRow v (a+b) := by
    funext a
    unfold integralRow
    simp_rw [kernel_shift]
  have le : 0 ≤ 2*π := by positivity
  rw [avg_as_rows,avg_as_rows,eq,turnRange,←intervalIntegral.integral_of_le le,
    intervalIntegral.integral_comp_add_right (integralRow v),←intervalIntegral.integral_of_le le]
  have t := (rows_periodic v).intervalIntegral_add_eq b 0
  rw [zero_add] at t
  rw [zero_add,add_comm (2*π) b,t]

theorem radial_only (v : ℂ) : avg (kernel v) = avg (kernel (‖v‖:ℂ)) := by
  have e : unitVec v.arg * (‖v‖:ℂ) = v := by
    rw [mul_comm]
    simpa only [unitVec,Complex.ofReal_cos,Complex.ofReal_sin] using Complex.norm_mul_cos_add_sin_mul_I v
  simpa only [e] using averaged_rotation (‖v‖:ℂ) v.arg
end Disk13
