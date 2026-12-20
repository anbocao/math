import Disk13.Components
import Disk13.Counting
import Disk13.Price
import Disk13.Enclosure
noncomputable section
namespace Disk13
open Finset Real MeasureTheory
abbrev Ang := ℝ × ℝ
def unitVec (a : ℝ) : ℂ := (cos a : ℂ) + (sin a : ℂ) * Complex.I
def lattice (m n : ℤ) : ℂ := (2*m+n : ℂ) + (n : ℂ) * (√3 : ℝ) * Complex.I
/-- Truncate at 2 since even the corners of the hexagon are closer than 2.
On the signed sector H ranges from 1 to 2/√3. -/
def copyRadius (e w : ℂ) :=
   if 0 < scalar e w then min 2 (‖w‖^2/(2 * scalar e w)) else 2
def radius (v : ℂ) (z : Ang) : ℝ :=
   ⨅ k : ℤ × ℤ, copyRadius (unitVec z.2) (unitVec z.1 * v + lattice k.1 k.2)
def H (t : ℝ) := max 0 (min 2 (1/cos t))
def rayLoss (v : ℂ) (z : Ang) : ℝ :=
   max 0 (((min (radius v z) (H z.2))^2 - 1)/2)
/-- Include ties at radius 1. The interval checks still upper bound this
version, and there is no need for an almost-everywhere tie lemma. -/
def kernel (v : ℂ) (z : Ang) : ℝ :=
   let diff := price z.2 - rayLoss v z
   if 1 ≤ radius v z then max diff (diff/12) else 0
def losses (p : Cloud) (s : Finset Idx) (i : Idx) (z : Ang) : ℝ :=
  if h : (s.erase i).Nonempty then
    (s.erase i).sup' h (fun j => rayLoss (p j-p i) z)
  else 0

theorem unit_norm (a : ℝ) : ‖unitVec a‖ = 1 := by
  have k : ‖unitVec a‖^2 = 1 := by
    simp [unitVec]
  nlinarith [norm_nonneg (unitVec a)]

theorem radius_nonneg (v : ℂ) (z : Ang) : 0 ≤ radius v z := by
  apply le_ciInf
  intro k
  unfold copyRadius
  split
  · exact le_min (by norm_num) (by positivity)
  · norm_num

theorem ray_bounds (v : ℂ) (z : Ang) : 0 ≤ rayLoss v z ∧ rayLoss v z ≤ 2 := by
  have a : 0 ≤ min (radius v z) (H z.2) := le_min (radius_nonneg _ _) (le_max_left _ _)
  have b : min (radius v z) (H z.2) ≤ 2 :=
    (min_le_right _ _).trans (max_le (by norm_num) (min_le_left _ _))
  exact ⟨le_max_left _ _,max_le (by norm_num) (by nlinarith)⟩

theorem kernel_bounds (v : ℂ) (z : Ang) : ‖kernel v z‖ ≤ 2 := by
  have h := ray_bounds v z
  have a : 0 ≤ price z.2 := le_min (by norm_num) (by positivity)
  have b : price z.2 ≤ 1/50 := min_le_left _ _
  rw [Real.norm_eq_abs]
  simp only [kernel]
  split
  · exact abs_le.mpr ⟨le_max_of_le_left (by linarith),max_le (by linarith) (by linarith)⟩
  · norm_num

theorem measurable_radius (v : ℂ) : Measurable (radius v) := by
  apply Measurable.iInf
  intro k
  let e := fun z : Ang => unitVec z.2
  let w := fun z : Ang => unitVec z.1 * v + lattice k.1 k.2
  have he : Continuous e := by unfold e unitVec; fun_prop
  have hw : Continuous w := by unfold w unitVec; fun_prop
  have hs : Continuous (fun z => scalar (e z) (w z)) := by unfold scalar; fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const hs.measurable)
    (measurable_const.min ((hw.norm.measurable.pow_const 2).div
       (measurable_const.mul hs.measurable))) measurable_const

theorem measurable_ray (v : ℂ) : Measurable (rayLoss v) := by
  have hm : Measurable (fun z : Ang => H z.2) :=
    measurable_const.max (measurable_const.min (measurable_const.div
      (Real.measurable_cos.comp measurable_snd)))
  exact measurable_const.max (((((measurable_radius v).min hm).pow_const 2).sub
    measurable_const).div measurable_const)

instance : IsFiniteMeasure angles := by unfold angles; infer_instance

theorem kernel_integrable (v : ℂ) : Integrable (kernel v) angles := by
  have mt : Measurable tan := by
    simp_rw [show tan = fun x => sin x / cos x from funext tan_eq_sin_div_cos]
    exact Real.measurable_sin.div Real.measurable_cos
  have mp : Measurable (fun z : Ang => price z.2) :=
    measurable_const.min (((mt.comp measurable_snd).pow_const 2).div measurable_const)
  have md := mp.sub (measurable_ray v)
  have mk : Measurable (kernel v) :=
    Measurable.ite (measurableSet_le measurable_const (measurable_radius v))
      (md.max (md.div measurable_const)) measurable_const
  exact Integrable.of_bound mk.aestronglyMeasurable 2 (Filter.Eventually.of_forall (kernel_bounds v))

theorem losses_integrable (p : Cloud) (s : Finset Idx) (i : Idx) :
    Integrable (losses p s i) angles := by
  by_cases h : (s.erase i).Nonempty
  · let f := fun j => rayLoss (p j-p i)
    have e : losses p s i = (s.erase i).sup' h f := by
      funext z
      simp [losses,h,Finset.sup'_apply,f]
    rw [e]
    have m := Finset.measurable_sup' h (f:=f) fun j _ => measurable_ray _
    apply Integrable.of_bound m.aestronglyMeasurable 2
    apply Filter.Eventually.of_forall
    intro z
    rw [Finset.sup'_apply]
    obtain ⟨j,_,eq⟩ := exists_mem_eq_sup' h (fun j => f j z)
    rw [eq,Real.norm_eq_abs]
    exact (abs_of_nonneg (ray_bounds _ _).1).le.trans (ray_bounds _ _).2
  · simp [show losses p s i = (fun _ => (0:ℝ)) by funext z; simp [losses,h]]
end Disk13
