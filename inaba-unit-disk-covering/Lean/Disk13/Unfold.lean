import Disk13.Sixfold
noncomputable section
namespace Disk13
open MeasureTheory Real

def sliceLoss (p : Cloud) (s : Finset Idx) (i : Idx) (a t : ℝ) :=
  losses p s i (a,t)

def piece (p : Cloud) (s : Finset Idx) (i : Idx) (a : ℝ) (k : Fin 6) :=
  project (unitVec a * p i) (rotate (-turn k) ⁻¹' patch (sliceLoss p s i (a + -turn k)))

theorem slice_meas (p : Cloud) (s : Finset Idx) (i : Idx) (a : ℝ) :
    Measurable (sliceLoss p s i a) :=
  (measurable_losses p s i).comp (measurable_const.prodMk measurable_id)

theorem sector_point {g : ℝ → ℝ} (t θ : ℝ) (ht : 1 ≤ t) (ha : θ ∈ sector)
    (hu : t ≤ H θ) (hl : g θ ≤ (t^2-1)/2) :
    (t:ℂ)*unitVec θ ∈ patch g := by
  have ar : ((t:ℂ)*unitVec θ).arg = θ := by
    have h : θ ∈ Set.Ioc (-π) π := ⟨by linarith [ha.1,pi_pos],by linarith [ha.2,pi_pos]⟩
    simpa only [unitVec,Complex.ofReal_cos,Complex.ofReal_sin] using
      Complex.arg_mul_cos_add_sin_mul_I (r:=t) (by linarith) h
  have e : ‖(t:ℂ)*unitVec θ‖ = t := by
    rw [norm_mul,unit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  unfold patch
  rw [Set.mem_setOf_eq,ar,e]
  exact ⟨ha,(Real.sqrt_le_iff.mpr ⟨by linarith,by linarith⟩),hu⟩

theorem cell_piece (p : Cloud) (s : Finset Idx) (i : Idx) (z : Frame)
    (gen : ordinaryAngle p z.1) (hin : shift z ∈ boxC) (hc : z ∈ cell p s i) :
    shift z ∈ ⋃ k : Fin 6, piece p s i z.1 k := by
  obtain ⟨n,hn⟩ := closest_site p i z
  let x := shift z - (unitVec z.1 * p i + lat n)
  have hx : ‖x‖ = torusDist p i z := by
    rw [hn,show x = _ from rfl]
    exact norm_sub_rev _ _
  have ht : 1 ≤ ‖x‖ := hx.symm ▸ hc.1
  obtain ⟨k,θ,hθ,rot⟩ := fold_vector x
  let u := unitVec (-turn k)
  have norm (w : ℂ) : ‖u*w‖ = ‖w‖ := by rw [norm_mul,unit_norm,one_mul]
  apply Set.mem_iUnion.mpr
  refine ⟨k,Set.mem_iUnion.mpr ⟨n,hin,?_⟩⟩
  change rotate (-turn k) x ∈ patch (sliceLoss p s i (z.1 + -turn k))
  rw [rotate_mul,rot]
  apply sector_point _ _ ht hθ
  · apply hex_side _ _ ht hθ
    obtain ⟨m,hm⟩ := forward_side k
    have d := site_le p i z (n+m)
    rw [←hx] at d
    have eq : lat m - x = unitVec z.1 * p i + lat (n+m) - shift z := by
      rw [lat_add]; unfold x; ring
    rw [←hm,←rot,←mul_sub,norm,eq]
    exact d
  · apply radial_cut _ _ _ _ _ ht
    intro j hj
    obtain ⟨hne,mem⟩ := Finset.mem_erase.mp hj
    obtain ⟨l,hl⟩ := closest_site p j z
    obtain ⟨m,hm⟩ := inverse_image_lat k (l-n)
    let w := unitVec z.1 * (p j-p i) + lat (l-n)
    have eq : unitVec (z.1 + -turn k) * (p j-p i) + lat m = u*w := by
      rw [unit_add,←hm]
      unfold w u
      ring
    refine ⟨m,?_,?_⟩
    · change unitVec (z.1 + -turn k) * (p j-p i) + lat m ≠ 0
      rw [eq]
      exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [unit_norm]; norm_num)) (gen i j hne.symm _)
    · change ‖unitVec (z.1 + -turn k) * (p j-p i) + lat m - (‖x‖:ℂ)*unitVec θ‖ ≤ ‖x‖
      have e : w - x = unitVec z.1 * p j + lat l - shift z := by
        unfold x w
        rw [lat_sub]; ring
      rw [eq,←rot,←mul_sub,norm,e,hx]
      exact hl.ge.trans (hc.2 j mem)

def fiber (p : Cloud) (s : Finset Idx) (i : Idx) (a : ℝ) :=
   {y : ℝ × ℝ | y ∈ rect ∧ (a,y) ∈ cell p s i}

theorem fiber_meas (p : Cloud) (s : Finset Idx) (i : Idx) (a : ℝ) :
    MeasurableSet (fiber p s i a) := by
  have m (j : Idx) : Measurable (fun y : ℝ × ℝ => torusDist p j (a,y)) :=
    (measurable_torus p j).comp (measurable_const.prodMk measurable_id)
  change MeasurableSet {y | y ∈ rect ∧ 1 ≤ torusDist p i (a,y) ∧ ∀ j ∈ s, torusDist p j (a,y) ≤ torusDist p i (a,y)}
  simp only [Set.setOf_and,Set.setOf_forall]
  exact meas_rect.inter ((measurableSet_le measurable_const (m i)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_le (m j) (m i)))

theorem fiber_bound (p : Cloud) (s : Finset Idx) (i : Idx) (a : ℝ)
    (h : ordinaryAngle p a) :
    volume.real (fiber p s i a) ≤
      ∑ k : Fin 6, (sideArea - ∫ t in sector, sliceLoss p s i (a + -turn k) t) := by
  have sub : Complex.measurableEquivRealProd ⁻¹' fiber p s i a ⊆ ⋃ k, piece p s i a k := by
    intro x hx
    obtain ⟨b,c⟩ := hx
    have f := cell_piece p s i (a,Complex.measurableEquivRealProd x) h ?_ c
    · simpa [shift] using f
    · simpa [shift] using (show x ∈ boxC from b)
  have fin : volume (⋃ k, piece p s i a k) ≠ ⊤ :=
    ne_top_of_le_ne_top box_finite (measure_mono (Set.iUnion_subset fun _ => project_sub _ _))
  rw [←Complex.volume_preserving_equiv_real_prod.measureReal_preimage
    (fiber_meas p s i a).nullMeasurableSet]
  apply (measureReal_mono sub fin).trans
  apply (measureReal_iUnion_fintype_le (piece p s i a)).trans
  refine Finset.sum_le_sum fun k _ => ?_
  rw [←patch_area (slice_meas p s i (a + -turn k)) (loss_range p s i _)]
  exact project_rotated _ _ _ (slice_meas _ _ _ _)
end Disk13
