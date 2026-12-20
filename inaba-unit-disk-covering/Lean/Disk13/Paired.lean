import Disk13.Opposite
noncomputable section
namespace Disk13
open Real MeasureTheory

theorem paired_row (r a : ℝ) (hr : 0 < r) (hs : r ≤ 0.006) (ha : a ∈ Set.Icc 0 π) :
    integralRow (r:ℂ) a + integralRow (r:ℂ) (a+π) ≤ -0.00016 := by
  have i := row_integrable (r:ℂ) a
  have j := row_integrable (r:ℂ) (a+π)
  have c : IntegrableOn cap sector volume := cap_cont.integrableOn_Icc
  have k : IntegrableOn (fun _ => (0.0248:ℝ)) sector volume := by
    unfold sector; exact integrable_const _
  have d : IntegrableOn (fun θ => (0.0248-cap θ)/12) sector volume :=
    (k.sub c).div_const _
  have m := toll_int (show MeasurableSet innerArc from measurableSet_Icc) 0.0044
  have t := toll_int (show MeasurableSet (sideArc a) from measurableSet_Icc) 0.02
  have g := integral_mono_ae (i.add j) ((d.add m).add t) (by
    filter_upwards [ae_restrict_mem (show MeasurableSet sector from measurableSet_Icc)] with θ hθ
    exact paired_pointwise _ _ _ hr hs ha hθ)
  rw [integral_add' i j,integral_add' (d.add m) t,integral_add' d m,integral_div,
    integral_sub k c,cap_integral,setIntegral_const,smul_eq_mul] at g
  have vol : volume.real sector = π/3 := by
    rw [sector,volume_real_Icc,max_eq_left (by linarith [pi_pos])]; ring
  rw [vol,sideArea] at g
  have root : 1.732 ≤ √3 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3]
  have m' := toll_le (-0.23) 0.23 0.0044 (by norm_num) (by norm_num)
  have t' := toll_le (a-π/2-0.0031) (a-π/2+0.0031) 0.02 (by linarith) (by norm_num)
  unfold innerArc sideArc at g
  apply g.trans
  linarith only [root,m',t',pi_lt_d20]

/-- A strictly negative average, valid arbitrarily close to the origin. -/
theorem paired_average (r : ℝ) (hr : 0 < r) (hs : r ≤ 0.006) :
    avg (kernel (r:ℂ)) ≤ -0.00048 := by
  have le : (0:ℝ) ≤ 2*π := by positivity
  have it := (intervalIntegrable_iff_integrableOn_Ioc_of_le le).mpr (rows_integrable (r:ℂ))
  have mid : π ≤ 2*π := by linarith [pi_pos]
  have i : IntervalIntegrable (integralRow (r:ℂ)) volume 0 π := it.mono_set (by
    rw [Set.uIcc_of_le pi_pos.le,Set.uIcc_of_le le]
    exact Set.Icc_subset_Icc le_rfl mid)
  have j : IntervalIntegrable (integralRow (r:ℂ)) volume π (2*π) := it.mono_set (by
    rw [Set.uIcc_of_le mid,Set.uIcc_of_le le]
    exact Set.Icc_subset_Icc pi_pos.le le_rfl)
  have w := j.comp_add_right π
  rw [sub_self,show 2*π-π=π by ring] at w
  have m := intervalIntegral.integral_mono_on pi_pos.le (i.add w)
    (intervalIntegrable_const (c:=(-0.00016:ℝ))) (fun a ha => paired_row _ _ hr hs ha)
  rw [intervalIntegral.integral_add i w,intervalIntegral.integral_comp_add_right,
    zero_add,show π+π=2*π by ring,intervalIntegral.integral_add_adjacent_intervals i j,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero] at m
  rw [avg_as_rows,turnRange,←intervalIntegral.integral_of_le le]
  apply (mul_le_mul_of_nonneg_left m (by positivity : (0:ℝ) ≤ 3/π)).trans
  field_simp
  linarith [pi_pos]

/-- The only continuous input needed after keeping the opposite rotation. -/
def CoreEstimate : Prop :=
  ∀ r : ℝ, 0.006 ≤ r → r ≤ 48 →
    (band r → avg (kernel (r:ℂ)) ≤ 0.0034) ∧
    (¬band r → avg (kernel (r:ℂ)) ≤ 0.0024)

theorem compact_of_core (h : CoreEstimate) : CompactEstimate := by
  intro r hr hu
  by_cases hs : r ≤ 0.006
  · have t := paired_average r (by linarith) hs
    constructor <;> intro <;> linarith
  · exact h _ (le_of_not_ge hs) hu

theorem thirteen_from_core (h : CoreEstimate) (p : Cloud) (hp : Function.Injective p) :
    Covered p Finset.univ := thirteen_from_compact (compact_of_core h) p hp
end Disk13
