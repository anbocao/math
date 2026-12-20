import Disk13.ShortPoint
noncomputable section
namespace Disk13
open MeasureTheory Real

def narrow (a : ℝ) := Set.Icc (a-0.001) (a+0.001)
def middle := Set.Icc (-0.22:ℝ) 0.22
def toll (S : Set ℝ) (v : ℝ) := S.indicator (fun _ => v)

theorem toll_int {S : Set ℝ} (ms : MeasurableSet S) (v : ℝ) :
    IntegrableOn (toll S v) sector volume := by
  unfold sector
  exact (integrable_const v).indicator ms

theorem toll_le (a b v : ℝ) (ha : a ≤ b) (hv : 0 ≤ v) :
    (∫ t in sector, toll (Set.Icc a b) v t) ≤ (b-a)*v := by
  rw [toll,setIntegral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((measureReal_mono (Set.inter_subset_right (s:=sector)
    (t:=Set.Icc a b)) isCompact_Icc.measure_lt_top.ne).trans (by rw [volume_real_Icc,max_eq_left (by linarith)])) hv

theorem toll_nn (S : Set ℝ) {v : ℝ} (hv : 0 ≤ v) (θ : ℝ) :
    0 ≤ toll S v θ := Set.indicator_nonneg (fun _ _ => hv) θ

theorem tiny_pointwise (r a θ : ℝ) (hr : 0 < r) (hs : r ≤ 0.001) (aR : a ∈ turnRange)
    (hθ : θ ∈ sector) :
    kernel (r:ℂ) (a,θ) ≤ toll middle 0.0006 θ +
      toll (narrow (a-π/2)) 0.02 θ + toll (narrow (a-3*π/2)) 0.02 θ := by
  have n₁ := toll_nn middle (show 0 ≤ (0.0006:ℝ) by norm_num) θ
  have n₂ := toll_nn (narrow (a-π/2)) (show 0 ≤ (0.02:ℝ) by norm_num) θ
  have n₃ := toll_nn (narrow (a-3*π/2)) (show 0 ≤ (0.02:ℝ) by norm_num) θ
  have hp : price θ ≤ 0.02 := (min_le_left _ _).trans (by norm_num)
  have l0 := (ray_bounds (r:ℂ) (a,θ)).1
  simp only [kernel]
  split
  · rename_i pass
    rcases short_loss r a θ hr hs hθ pass with h|h
    · have e := narrow_cos (a-θ) (by linarith [aR.1,hθ.2]) (by linarith [aR.2,hθ.1]) h.1 h.2
      rcases e with e|e
      · have m : θ ∈ narrow (a-π/2) := ⟨by linarith [e.2],by linarith [e.1]⟩
        rw [show toll (narrow (a-π/2)) 0.02 θ = 0.02 from Set.indicator_of_mem m _]
        apply max_le <;> linarith
      · have m : θ ∈ narrow (a-3*π/2) := ⟨by linarith [e.2],by linarith [e.1]⟩
        rw [show toll (narrow (a-3*π/2)) 0.02 θ = 0.02 from Set.indicator_of_mem m _]
        apply max_le <;> linarith
    · by_cases m : θ ∈ middle
      · rw [show toll middle 0.0006 θ = 0.0006 from Set.indicator_of_mem m _]
        apply max_le <;> linarith [(cut_range θ hθ).2.1,price_le_cut θ hθ]
      · rw [cap_lower θ hθ m] at h
        apply max_le <;> linarith
  · linarith

theorem tiny_row (r a : ℝ) (hr : 0 < r) (hs : r ≤ 0.001) (aR : a ∈ turnRange) :
    integralRow (r:ℂ) a ≤ 0.000344 := by
  have im := toll_int (show MeasurableSet middle from measurableSet_Icc) 0.0006
  have inn (t : ℝ) := toll_int (show MeasurableSet (narrow t) from measurableSet_Icc) 0.02
  have e := integral_mono_ae (row_integrable (r:ℂ) a)
    ((im.add (inn (a-π/2))).add (inn (a-3*π/2))) (by
      filter_upwards [ae_restrict_mem (show MeasurableSet sector from measurableSet_Icc)] with θ hθ
      exact tiny_pointwise r a θ hr hs aR hθ)
  apply e.trans
  rw [integral_add' (im.add (inn (a-π/2))) (inn _),integral_add' im (inn _)]
  have t (y : ℝ) : (∫ x in sector, toll (narrow y) 0.02 x) ≤ 0.00004 := by
    apply (toll_le _ _ _ (by linarith : y - 0.001 ≤ y + 0.001) (by norm_num : (0:ℝ) ≤ 0.02)).trans
    linarith
  unfold middle
  linarith [t (a-π/2), t (a-3*π/2),toll_le (-0.22) 0.22 0.0006 (by norm_num) (by norm_num)]

theorem tiny_average (r : ℝ) (hr : 0 < r) (hs : r ≤ 0.001) :
    avg (kernel (r:ℂ)) ≤ 0.002064 := by
  have e := integral_mono_ae (rows_integrable (r:ℂ))
    (integrable_const (μ:=volume.restrict turnRange) (0.000344:ℝ)) (by
      filter_upwards [ae_restrict_mem (show MeasurableSet turnRange from measurableSet_Ioc)] with a ha
      exact tiny_row r a hr hs ha)
  rw [setIntegral_const,turnRange,volume_real_Ioc,sub_zero,max_eq_left (by positivity),smul_eq_mul] at e
  rw [avg_as_rows]
  apply (mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ 3/π)).trans
  field_simp
  linarith [pi_pos]
end Disk13
