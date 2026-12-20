import Disk13.Projection
noncomputable section
namespace Disk13
open MeasureTheory Real Finset

theorem lat_add (k l : Index) : lat (k+l) = lat k + lat l := by
  simp only [lat,lattice,Prod.fst_add,Prod.snd_add,Int.cast_add]; ring

theorem lat_sub (k l : Index) : lat (k-l) = lat k - lat l := by
  simp only [lat,lattice,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]; ring

theorem coeff_bound (k : Index) : (k.1:ℝ)^2 + (k.2:ℝ)^2 ≤ ‖lat k‖^2 := by
  have e : ‖lat k‖^2 = 4*((k.1:ℝ)^2 + k.1*k.2 + (k.2:ℝ)^2) := by
    norm_num [lat,lattice,Complex.sq_norm,Complex.normSq_apply]
    linarith only [congrArg (fun x : ℝ => (k.2:ℝ)^2*x) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
  nlinarith [sq_nonneg ((k.1:ℝ)+k.2)]

theorem closest (z : ℂ) : ∃ k : Index, ∀ j : Index, ‖z+lat k‖ ≤ ‖z+lat j‖ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*‖z‖)
  let I := Finset.Icc (-(n:ℤ)) (n:ℤ)
  have mem : (0:ℤ) ∈ I := by simp [I]
  have ne : (I ×ˢ I).Nonempty := ⟨(0,0),mem_product.mpr ⟨mem,mem⟩⟩
  obtain ⟨k,_,hk⟩ := exists_min_image _ (fun t => ‖z+lat t‖) ne
  refine ⟨k,fun j => ?_⟩
  have small := hk (0,0) (mem_product.mpr ⟨mem,mem⟩)
  simp [lat,lattice] at small
  by_cases h : ‖z+lat j‖ ≤ ‖z‖
  · have len : ‖lat j‖ < n := by
      have t := norm_sub_le (z+lat j) z
      rw [add_sub_cancel_left] at t
      linarith
    have r := coeff_bound j
    have m : (j.1:ℝ)^2 + (j.2:ℝ)^2 < (n:ℝ)^2 := by nlinarith [norm_nonneg (lat j)]
    have aux (a : ℤ) (ha : (a:ℝ)^2 < (n:ℝ)^2) : a ∈ I := by
      rw [mem_Icc]
      have h' : -(n:ℝ) ≤ a ∧ (a:ℝ) ≤ n := by constructor <;> nlinarith [(Nat.cast_nonneg (α:=ℝ) n)]
      exact_mod_cast h'
    exact hk j (mem_product.mpr ⟨aux _ (by nlinarith),aux _ (by nlinarith)⟩)
  · exact small.trans (le_of_not_ge h)

theorem closest_site (p : Cloud) (i : Idx) (z : Frame) :
    ∃ k, torusDist p i z = separation p i z k := by
  obtain ⟨k,hk⟩ := closest (unitVec z.1 * p i-shift z)
  refine ⟨k,le_antisymm (ciInf_le ?_ k) (le_ciInf fun j => ?_)⟩
  · refine ⟨0,?_⟩
    rintro _ ⟨j,rfl⟩
    exact norm_nonneg _
  · simpa only [separation,lat,sub_add_eq_add_sub] using hk j

theorem site_le (p : Cloud) (i : Idx) (z : Frame) (k : Index) :
    torusDist p i z ≤ separation p i z k := by
  apply ciInf_le _ k
  refine ⟨0,?_⟩
  rintro _ ⟨j,rfl⟩
  exact norm_nonneg _

theorem unit_add (a b : ℝ) : unitVec (a+b) = unitVec a * unitVec b := by
  apply Complex.ext <;> simp only [unitVec,Real.sin_add,Real.cos_add,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im] <;> ring

theorem unit_period (a : ℝ) : unitVec (a+2*π) = unitVec a := by
  rw [unitVec,unitVec,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem arg_unit (a : ℝ) (ha : a ∈ Set.Ioc (-π) π) : (unitVec a).arg = a := by
  simpa only [unitVec,Complex.ofReal_cos,Complex.ofReal_sin] using Complex.arg_cos_add_sin_mul_I ha

theorem unit_inj : Set.InjOn unitVec (Set.Ioc 0 (2*π)) := by
  intro a ha b hb h
  have m (r : ℝ) (hr : r ∈ Set.Ioc 0 (2*π)) : r + -π ∈ Set.Ioc (-π) π :=
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have f := arg_unit (a + -π) (m a ha)
  rw [unit_add,h,←unit_add,arg_unit _ (m b hb)] at f
  linarith

def ordinaryAngle (p : Cloud) (a : ℝ) :=
  ∀ i j : Idx, i ≠ j → ∀ k : Index, unitVec a * (p j-p i) + lat k ≠ 0

theorem regular_ae (p : Cloud) (inj : Function.Injective p) :
    ∀ᵐ a ∂volume.restrict (Set.Ioc 0 (2*π)), ordinaryAngle p a := by
  unfold ordinaryAngle
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun ne =>
    ae_all_iff.mpr fun k => ?_
  rw [ae_restrict_iff' measurableSet_Ioc,ae_iff]
  apply Set.Countable.measure_zero
  apply Set.Subsingleton.countable
  intro a ha b hb
  simp only [Set.mem_setOf_eq,not_forall,not_not] at ha hb
  obtain ⟨ma,ea⟩ := ha
  obtain ⟨mb,eb⟩ := hb
  apply unit_inj ma mb
  exact mul_right_cancel₀ (sub_ne_zero.mpr (inj.ne ne.symm)) (add_right_cancel (ea.trans eb.symm))
end Disk13
