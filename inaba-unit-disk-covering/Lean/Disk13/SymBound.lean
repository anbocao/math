import Disk13.Sym
import Disk13.Fast
/-! Local enclosure helpers for the six rotated copies. -/
noncomputable section
namespace Disk13
open Real

theorem eroded_lower (m q : ℝ) (hm : 0 < m) (hq : 0 ≤ q) :
    m ≤ eroded q ↔ √(2*m+1) ≤ q := by
  rw [eroded,le_max_iff,or_iff_right (not_le.mpr hm),Real.sqrt_le_iff]
  exact ⟨fun h => ⟨hq,by linarith⟩,fun h => by linarith [h.2]⟩

theorem all_copy_nonneg (u w : ℂ) : 0 ≤ copyRadius u w := by
  unfold copyRadius
  split
  · exact le_min (by norm_num) (by positivity)
  · norm_num

theorem rayLoss_rot_lower (w : ℂ) (k : ℕ) (t m : ℝ) (hcap : m ≤ eroded (H t))
    (hc : ∀ j : Index, m ≤ eroded (copyRadius (unitVec (t-k*(π/3))) (w+lat j))) :
    m ≤ rayLoss w (k*(π/3),t) := by
  rcases le_or_gt m 0 with hm|hm
  · exact hm.trans (ray_bounds _ _).1
  have h0 : 0 ≤ H t := le_max_left _ _
  change m ≤ eroded (min (radius _ _) (H t))
  rw [eroded_lower m _ hm (le_min (radius_nonneg _ _) h0),le_min_iff,radius_rot]
  exact ⟨le_ciInf (fun j => (eroded_lower _ _ hm (all_copy_nonneg _ _)).mp (hc j)),
    (eroded_lower m _ hm h0).mp hcap⟩

theorem radius_rot_exclude (w : ℂ) (k : ℕ) (t : ℝ) (j : Index)
    (h : ‖w+lat j-unitVec (t-k*(π/3))‖ < 1) :
    radius w (k*(π/3),t) < 1 := by
  let f := fun i : Index => copyRadius (unitVec (t-k*(π/3))) (w+lat i)
  have b : BddBelow (Set.range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    exact all_copy_nonneg _ _
  rw [radius_rot]
  apply lt_of_le_of_lt (ciInf_le b j)
  let e := unitVec (t-k*(π/3))
  have he : ‖e‖ = 1 := unit_norm _
  have d := norm_difference (w+lat j) e he 1
  rw [Complex.ofReal_one,one_mul] at d
  change ‖w+lat j-e‖ < 1 at h
  have neg : ‖w+lat j‖^2 < 2*scalar e (w+lat j) := by
    nlinarith [norm_nonneg (w+lat j-e)]
  have pos : 0 < scalar e (w+lat j) := by nlinarith [sq_nonneg ‖w+lat j‖]
  change copyRadius e (w+lat j) < 1
  rw [copyRadius,if_pos pos]
  exact lt_of_le_of_lt (min_le_right _ _) ((div_lt_iff₀ (by positivity)).mpr (by linarith))

theorem kernel_rot_exclude (w : ℂ) (k : ℕ) (t : ℝ) (j : Index)
    (h : ‖w+lat j-unitVec (t-k*(π/3))‖ < 1) :
    kernel w (k*(π/3),t) = 0 := by
  simp only [kernel,if_neg (not_le.mpr (radius_rot_exclude w k t j h))]

theorem kernel_rot_upper (w : ℂ) (k : ℕ) (t m p : ℝ) (hp : price t ≤ p)
    (hcap : m ≤ eroded (H t))
    (hc : ∀ j : Index, m ≤ eroded (copyRadius (unitVec (t-k*(π/3))) (w+lat j))) :
    kernel w (k*(π/3),t) ≤ max (p-m) ((p-m)/12) := by
  have l := rayLoss_rot_lower w k t m hcap hc
  simp only [kernel]
  split
  · exact max_le_max (by linarith) (by linarith)
  · rename_i off
    rw [loss_off _ _ off] at l
    have pp : 0 ≤ price t := le_min (by norm_num) (by positivity)
    exact le_max_of_le_left (by linarith)

namespace Fast

/-- The signed fixed-point cost upper-bounds the true kernel throughout
a ray interval once exclusion and the per-copy lower bounds are known. -/
theorem fan_point (v : ℂ) (k : ℕ) (t : ℝ) (m P : ℤ) (hθ : t ∈ sector)
    (hP : 0 ≤ P ∧ price t ≤ (P:ℝ)/S)
    (hc : m < 0 → ∃ j : Index, ‖v+lat j-unitVec (t-k*(π/3))‖ < 1)
    (hl : 0 ≤ m → (m:ℝ)/S ≤ eroded (H t) ∧
        ∀ j : Index, (m:ℝ)/S ≤ eroded (copyRadius (unitVec (t-k*(π/3))) (v+lat j))) :
    kernel v (k*(π/3),t) ≤
      ((if m < 0 then (0:ℤ) else max (12*(P-m)) (P-m) : ℤ):ℝ)/(12*S) := by
  obtain ⟨_,_⟩ := hθ
  by_cases h : m < 0
  · obtain ⟨j,hj⟩ := hc h
    rw [if_pos h,kernel_rot_exclude v k t j hj]
    simp
  obtain ⟨cap,copies⟩ := hl (le_of_not_gt h)
  apply (kernel_rot_upper v k t _ _ hP.2 cap copies).trans
  rw [if_neg h]
  push_cast
  rw [← max_div_div_right (by positivity : (0:ℝ) ≤ 12*1000000)]
  exact max_le_max (by linarith) (by linarith)

/-- The hexagon has circumradius 2/√3 < 1.155. Copies with length at
least 2.31 impose no additional loss restriction. -/
theorem far_cap (q : ℂ) (t u : ℝ) (hθ : t ∈ sector) (hq : 2.31 ≤ ‖q‖) :
    eroded (H t) ≤ eroded (copyRadius (unitVec u) q) := by
  have hc := cos_pos_of_mem_Ioo (sector_mem hθ)
  have x := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t)
    (by linarith [pi_pos] : π/6 ≤ π) (abs_le.mpr hθ)
  rw [cos_abs,cos_pi_div_six] at x
  have hh : H t ≤ 1.155 := by
    rw [(H_sector _ hθ).1]
    apply (div_le_iff₀ hc).mpr
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3]
  have hn : 0 ≤ H t := le_max_left _ _
  have d : H t ≤ ‖q-(H t:ℂ)*unitVec u‖ := by
    have m := norm_sub_norm_le q ((H t:ℂ)*unitVec u)
    rw [norm_mul,unit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn] at m
    linarith
  have r := threshold_copy _ _ (unit_norm u) (H t) hn (by linarith) d
  unfold eroded
  exact max_le_max le_rfl (by nlinarith)

end Fast
end Disk13
