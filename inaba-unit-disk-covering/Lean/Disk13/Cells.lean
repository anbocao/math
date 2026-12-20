import Disk13.Lattice
/-! A rectangular fundamental region, with one additional coordinate for rotation.
A cell contains all translations whose farthest site is i, at distance at least 1.
Ties are allowed. The cell estimate is established in Disk13.Area. -/
noncomputable section
namespace Disk13
open MeasureTheory Finset Real
abbrev Frame := ℝ × ℝ × ℝ

def frames : Measure Frame :=
  (volume.restrict (Set.Ioc (0:ℝ) (2*π))).prod
    ((volume.restrict (Set.Ioc (0:ℝ) 2)).prod (volume.restrict (Set.Ioc (0:ℝ) (√3))))
instance : IsFiniteMeasure frames := by unfold frames; infer_instance

def shift (z : Frame) : ℂ := (z.2.1 : ℂ) + (z.2.2 : ℂ)*Complex.I
def separation (p : Cloud) (i : Idx) (z : Frame) (k : ℤ × ℤ) :=
  ‖unitVec z.1*p i + lattice k.1 k.2 - shift z‖
def torusDist (p : Cloud) (i : Idx) (z : Frame) : ℝ := ⨅ k, separation p i z k
def cell (p : Cloud) (s : Finset Idx) (i : Idx) : Set Frame :=
  { z | 1 ≤ torusDist p i z ∧ ∀ j ∈ s, torusDist p j z ≤ torusDist p i z }
def occupied (p : Cloud) (s : Finset Idx) (i : Idx) :=
  (cell p s i).indicator (fun _ => (1:ℝ))

def cellArea (p : Cloud) (s : Finset Idx) (i : Idx) :=
  (∫ z, occupied p s i z ∂frames) / (2*π)

theorem frames_mass : (∫ _z, (1:ℝ) ∂frames) = 2*π * (2*√3) := by
  rw [integral_const,smul_eq_mul,mul_one]
  have g : 0 ≤ √3 := by positivity
  simp [frames,Measure.real,Measure.prod_apply,Measure.restrict_apply,
    Real.volume_Ioc,ENNReal.toReal_mul,ENNReal.toReal_ofReal,g,pi_pos.le]
  ring

theorem measurable_torus (p : Cloud) (i : Idx) : Measurable (torusDist p i) := by
  apply Measurable.iInf
  intro k
  exact (show Continuous (fun z => separation p i z k) by
    unfold separation unitVec shift
    fun_prop).measurable

theorem occupied_integrable (p : Cloud) (s : Finset Idx) (i : Idx) :
    Integrable (occupied p s i) frames := by
  apply (integrable_const (1:ℝ)).indicator
  unfold cell
  rw [Set.setOf_and]
  apply MeasurableSet.inter (measurableSet_le measurable_const (measurable_torus _ _))
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_torus p j) (measurable_torus p i)

theorem occupies_one (p : Cloud) (s : Finset Idx) (bad : ¬Covered p s) (z : Frame) :
    1 ≤ ∑ i ∈ s, occupied p s i z := by
  have miss : ∃ j ∈ s, ∀ k : ℤ × ℤ, 1 ≤ separation p j z k := by
    by_contra! all
    exact bad (from_shift p s z.1 (shift z) all)
  obtain ⟨j,hj,h⟩ := miss
  obtain ⟨i,hi,far⟩ := exists_max_image s (fun i => torusDist p i z) ⟨j,hj⟩
  have hz : z ∈ cell p s i := ⟨(le_ciInf h).trans (far j hj),far⟩
  calc
    1 = occupied p s i z := (Set.indicator_of_mem hz (fun _ => (1:ℝ))).symm
    _ ≤ _ := single_le_sum (f:=fun k => occupied p s k z)
      (fun k _ => Set.indicator_nonneg (fun _ _ => by norm_num) _) hi

theorem sum_cells (p : Cloud) (s : Finset Idx) (bad : ¬Covered p s) :
    2*√3 ≤ ∑ i ∈ s, cellArea p s i := by
  have int (i) (_ : i ∈ s) := occupied_integrable p s i
  have le := integral_mono (integrable_const (μ:=frames) (1:ℝ))
    (integrable_finset_sum s (f:=occupied p s) int) (occupies_one p s bad)
  rw [frames_mass,integral_finset_sum _ int] at le
  unfold cellArea
  rw [←sum_div, le_div_iff₀ (by positivity : (0:ℝ) < 2*π),mul_comm]
  exact le

/-- The one-cell formula. This statement concerns arbitrary sites.
There is no noncoverage assumption. It asks for one direction of the identity
obtained by unfolding a torus cell into its Voronoi hexagon and using polar
coordinates. -/
def CellFormula : Prop :=
  ∀ (p : Cloud) (_ : Function.Injective p) (s : Finset Idx) (i : Idx), i ∈ s →
    cellArea p s i + avg (losses p s i) ≤ 2*√3 - π

theorem loss_bound (area : CellFormula) (p : Cloud) (hp : Function.Injective p)
    (s : Finset Idx) (bad : ¬ Covered p s) :
    ∑ i ∈ s, avg (losses p s i) ≤ s.card * (2*√3-π) - 2*√3 := by
  have h := sum_le_sum (s:=s) (area p hp s)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  linarith only [h,sum_cells p s bad]
end Disk13
