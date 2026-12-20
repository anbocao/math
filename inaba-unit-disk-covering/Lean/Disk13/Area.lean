import Disk13.Unfold
/-! The one-cell estimate, with no hypotheses about numerical integration. -/
noncomputable section
namespace Disk13
open MeasureTheory Real
def turnRange := Set.Ioc (0:ℝ) (2*π)
instance : IsFiniteMeasure (volume.restrict turnRange) := by unfold turnRange; infer_instance
def angularLoss (p : Cloud) (s : Finset Idx) (i : Idx) (a : ℝ) :=
  ∫ t in sector, sliceLoss p s i a t

theorem angular_period (p : Cloud) (s : Finset Idx) (i : Idx) :
    Function.Periodic (angularLoss p s i) (2*π) := by
  intro a
  have e (t : ℝ) : sliceLoss p s i (a+2*π) t = sliceLoss p s i a t := by
    simp [sliceLoss,losses,rayLoss,radius,unit_period]
  unfold angularLoss
  simp_rw [e]

theorem angular_meas (p : Cloud) (s : Finset Idx) (i : Idx) :
    Measurable (angularLoss p s i) := by
  have h : StronglyMeasurable (Function.uncurry (sliceLoss p s i)) :=
    (measurable_losses p s i).stronglyMeasurable
  exact (h.integral_prod_right (ν:=volume.restrict sector)).measurable

theorem angular_bd (p : Cloud) (s : Finset Idx) (i : Idx) (a : ℝ) :
    0 ≤ angularLoss p s i a ∧ angularLoss p s i a ≤ sideArea := by
  have ic : IntegrableOn cap sector volume := cap_cont.integrableOn_Icc
  have ml := slice_meas p s i a
  have h : ∀ᵐ t ∂volume.restrict sector, 0 ≤ sliceLoss p s i a t ∧ sliceLoss p s i a t ≤ cap t := by
    filter_upwards [ae_restrict_mem (show MeasurableSet sector from measurableSet_Icc)] with t ht
    exact loss_range p s i a t ht
  have il : IntegrableOn (sliceLoss p s i a) sector volume := by
    apply Integrable.mono' ic ml.aestronglyMeasurable
    filter_upwards [h] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ht.2
  refine ⟨integral_nonneg_of_ae (h.mono fun _ ht => ht.1),?_⟩
  rw [←cap_integral]
  exact integral_mono_ae il ic (h.mono fun _ ht => ht.2)

theorem angular_shift_int (p : Cloud) (s : Finset Idx) (i : Idx) (b : ℝ) :
    IntegrableOn (fun a => sideArea - angularLoss p s i (a+b)) turnRange volume := by
  apply Integrable.of_bound (C:=sideArea)
  · exact (measurable_const.sub ((angular_meas p s i).comp
      (measurable_id.add_const b))).aestronglyMeasurable
  · filter_upwards with a
    obtain ⟨x,y⟩ := angular_bd p s i (a+b)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr y)]
    linarith

theorem total_angular (p : Cloud) (s : Finset Idx) (i : Idx) :
    (∫ a in turnRange, angularLoss p s i a) = ∫ z, losses p s i z ∂angles := by
  rw [angles,integral_prod _ (losses_integrable p s i)]
  unfold angularLoss sector sliceLoss turnRange
  simp_rw [integral_Icc_eq_integral_Ioc]

theorem turn_average (p : Cloud) (s : Finset Idx) (i : Idx) (b : ℝ) :
    (∫ a in turnRange, sideArea - angularLoss p s i (a+b)) =
      2*π*sideArea - ∫ z, losses p s i z ∂angles := by
  have le : 0 ≤ 2*π := by positivity
  have il : IntegrableOn (fun a => angularLoss p s i (a+b)) turnRange volume := by
    have h : IntegrableOn (fun _ : ℝ => sideArea) turnRange volume := integrable_const _
    have hi := h.sub (angular_shift_int p s i b)
    change Integrable (fun a => sideArea - (sideArea - angularLoss p s i (a+b))) _ at hi
    simpa [IntegrableOn] using hi
  rw [integral_sub (integrable_const _) il,← total_angular p s i]
  unfold turnRange
  rw [←intervalIntegral.integral_of_le le,intervalIntegral.integral_const,
    ←intervalIntegral.integral_of_le le,←intervalIntegral.integral_of_le le,
    intervalIntegral.integral_comp_add_right (angularLoss p s i)]
  simp only [zero_add,sub_zero,smul_eq_mul]
  have per := (angular_period p s i).intervalIntegral_add_eq b 0
  rw [zero_add] at per
  rw [add_comm (2*π) b,per]

theorem one_cell (p : Cloud) (inj : Function.Injective p) (s : Finset Idx) (i : Idx) :
    cellArea p s i + avg (losses p s i) ≤ 2*√3 - π := by
  let J := fun a => ∫ y in rect, occupied p s i (a,y)
  have reg : Integrable (occupied p s i)
      ((volume.restrict turnRange).prod (volume.restrict rect)) := by
    have h := occupied_integrable p s i
    unfold frames at h
    rw [Measure.prod_restrict] at h
    exact h
  have m (a : ℝ) : J a = volume.real (fiber p s i a) := by
    rw [←integral_indicator_one (fiber_meas p s i a)]
    unfold J
    rw [←integral_indicator meas_rect]
    apply integral_congr_ae
    filter_upwards with y
    by_cases h : y ∈ rect
    · have mem : y ∈ fiber p s i a ↔ (a,y) ∈ cell p s i := and_iff_right h
      rw [Set.indicator_of_mem h]
      unfold occupied
      by_cases c : (a,y) ∈ cell p s i
      · rw [Set.indicator_of_mem c, Set.indicator_of_mem (mem.mpr c)]; rfl
      · rw [Set.indicator_of_notMem c,Set.indicator_of_notMem (mt mem.mp c)]
    · simp [fiber,h,Set.indicator]
  let f := fun k : Fin 6 => fun a : ℝ => sideArea - angularLoss p s i (a + -turn k)
  have fi (k : Fin 6) (_ : k ∈ Finset.univ) : Integrable (f k) (volume.restrict turnRange) :=
    angular_shift_int p s i _
  have h : (∫ a in turnRange, J a) ≤ ∫ a in turnRange, ∑ k : Fin 6, f k a := by
    apply integral_mono_ae reg.integral_prod_left (integrable_finset_sum _ fi)
    filter_upwards [regular_ae p inj] with a ha
    change J a ≤ _
    rw [m]
    exact fiber_bound p s i a ha
  rw [integral_finset_sum _ fi] at h
  unfold f at h
  simp_rw [turn_average,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  have identity : (∫ a in turnRange, J a) = ∫ z, occupied p s i z ∂frames := by
    unfold frames
    rw [Measure.prod_restrict]
    exact (integral_prod _ reg).symm
  rw [identity] at h
  unfold cellArea avg
  unfold sideArea at h
  field_simp
  linarith

theorem cell_formula : CellFormula := fun p hp s i _ => one_cell p hp s i
end Disk13
