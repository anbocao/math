import Disk13.Sector
noncomputable section
namespace Disk13
open MeasureTheory Real
open scoped ENNReal

def floorR (g : ℝ → ℝ) (θ : ℝ) := √(1+2*g θ)
def patch (g : ℝ → ℝ) : Set ℂ :=
  {x | x.arg ∈ sector ∧ ‖x‖ ∈ Set.Icc (floorR g x.arg) (H x.arg)}
def strip (g : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {q | q.2 ∈ sector ∧ q.1 ∈ Set.Icc (floorR g q.2) (H q.2)}

theorem floorR_range {g : ℝ → ℝ} {t : ℝ} (ht : t ∈ sector)
    (hg : 0 ≤ g t ∧ g t ≤ cap t) :
    1 ≤ floorR g t ∧ floorR g t ≤ H t ∧ (floorR g t)^2 = 1 + 2*g t := by
  have h : 0 ≤ 1+2*g t := by linarith [hg.1]
  have e : (floorR g t)^2 = 1+2*g t := sq_sqrt h
  have nn : 0 ≤ floorR g t := sqrt_nonneg _
  have b := (H_sector t ht).2.1
  rw [cap_area t ht] at hg
  exact ⟨by nlinarith [hg.1],by nlinarith [hg.2],e⟩

theorem patch_meas {g : ℝ → ℝ} (hg : Measurable g) : MeasurableSet (patch g) := by
  have hf : Measurable (floorR g) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.add (measurable_const.mul hg))
  exact (Complex.measurable_arg measurableSet_Icc).inter
    ((measurableSet_le (hf.comp Complex.measurable_arg) measurable_norm).inter
      (measurableSet_le measurable_norm (measurable_H.comp Complex.measurable_arg)))

theorem strip_meas {g : ℝ → ℝ} (hg : Measurable g) : MeasurableSet (strip g) := by
  have hf : Measurable (floorR g) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.add (measurable_const.mul hg))
  exact (measurable_snd measurableSet_Icc).inter
    ((measurableSet_le (hf.comp measurable_snd) measurable_fst).inter
      (measurableSet_le measurable_fst (measurable_H.comp measurable_snd)))

theorem patch_finite (g : ℝ → ℝ) : volume (patch g) ≠ ⊤ := by
  have h : patch g ⊆ Metric.closedBall 0 2 := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hz.2.2.trans (H_sector _ hz.1).2.2
  exact ne_of_lt (lt_of_le_of_lt (measure_mono h) (measure_closedBall_lt_top))

theorem strip_sub {g : ℝ → ℝ} (bound : ∀ t ∈ sector, 0 ≤ g t ∧ g t ≤ cap t) :
    strip g ⊆ Set.Icc (1:ℝ) 2 ×ˢ sector := by
  intro q h
  have e := floorR_range h.1 (bound _ h.1)
  exact ⟨⟨e.1.trans h.2.1,h.2.2.trans (H_sector _ h.1).2.2⟩,h.1⟩

theorem patch_area {g : ℝ → ℝ} (hg : Measurable g)
    (bound : ∀ t ∈ sector, 0 ≤ g t ∧ g t ≤ cap t) :
    volume.real (patch g) = sideArea - ∫ t in sector, g t := by
  let J := (strip g).indicator (fun q => q.1)
  have compact : IsCompact (Set.Icc (1:ℝ) 2 ×ˢ sector) := isCompact_Icc.prod isCompact_Icc
  have int : Integrable J volume := by
    apply (integrable_indicator_iff (strip_meas hg)).mpr
    exact (continuous_fst.continuousOn.integrableOn_compact compact).mono_set (strip_sub bound)
  have polar : volume.real (patch g) = ∫ q, J q := by
    rw [←integral_indicator_one (patch_meas hg),←Complex.integral_comp_polarCoord_symm]
    have sub : strip g ⊆ polarCoord.target := by
      rw [polarCoord_target]
      intro q h
      have u := strip_sub bound h
      exact ⟨lt_of_lt_of_le zero_lt_one u.1.1,
        ⟨by linarith [u.2.1,pi_pos],by linarith [u.2.2,pi_pos]⟩⟩
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=polarCoord.target)
      (f:=J) (fun q hq => Set.indicator_of_notMem (mt (@sub q) hq) _)]
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro q hq
    rw [polarCoord_target] at hq
    have a := Complex.arg_mul_cos_add_sin_mul_I (r:=q.1) hq.1
      (θ:=q.2) (Set.Ioo_subset_Ioc_self hq.2)
    have b : Complex.polarCoord.symm q ∈ patch g ↔ q ∈ strip g := by
      unfold patch strip
      simp only [Set.mem_setOf_eq,Complex.norm_polarCoord_symm,abs_of_pos
        (show 0 < q.1 from hq.1)]
      have ha : (Complex.polarCoord.symm q).arg = q.2 := by
        rw [Complex.polarCoord_symm_apply]
        simpa only [Complex.ofReal_cos,Complex.ofReal_sin] using a
      rw [ha]
    change q.1 • ((patch g).indicator (1 : ℂ → ℝ) (Complex.polarCoord.symm q)) = J q
    by_cases h : q ∈ strip g
    · rw [Set.indicator_of_mem (b.mpr h),show J q = q.1 from Set.indicator_of_mem h _]; simp
    · rw [Set.indicator_of_notMem (mt b.mp h),show J q = 0 from Set.indicator_of_notMem h _]; simp
  have rad (t : ℝ) : ∫ r : ℝ, J (r,t) = sector.indicator (fun t => cap t - g t) t := by
    by_cases ht : t ∈ sector
    · have e := floorR_range ht (bound t ht)
      have he : (fun r : ℝ => J (r,t)) = (Set.Icc (floorR g t) (H t)).indicator id := by
        funext r
        simp [J,strip,Set.indicator,ht]
      rw [he,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
        ←intervalIntegral.integral_of_le e.2.1,Set.indicator_of_mem ht]
      change (∫ r in floorR g t..H t, r) = cap t - g t
      rw [integral_id,e.2.2,cap_area t ht]
      ring
    · simp [J,strip,Set.indicator,ht]
  have gi : IntegrableOn g sector volume := by
    apply Integrable.mono' (cap_cont.integrableOn_Icc (μ:=volume)) hg.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a:=-(π/6)) (b:=π/6))] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (bound t ht).1]
    exact (bound t ht).2
  rw [polar]
  refine (integral_prod_symm J int).trans ?_
  simp_rw [rad]
  rw [integral_indicator (show MeasurableSet sector from measurableSet_Icc),
      integral_sub (show IntegrableOn cap sector volume from cap_cont.integrableOn_Icc) gi,cap_integral]
end Disk13
