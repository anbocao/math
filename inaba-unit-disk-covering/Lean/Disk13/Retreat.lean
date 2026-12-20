import Disk13.Boxes
/-! A uniform inward displacement protects the cap from nonzero translates.
This time keep the full cap, including negative kernel values. -/
noncomputable section
namespace Disk13
open Real MeasureTheory

theorem H_short (θ : ℝ) (h : θ ∈ sector) : H θ ≤ 1.16 := by
  have hc := cos_pos_of_mem_Ioo (sector_mem h)
  have x := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ)
    (by linarith [pi_pos] : π/6 ≤ π) (abs_le.mpr h)
  rw [cos_abs,cos_pi_div_six] at x
  rw [(H_sector _ h).1]
  apply (div_le_iff₀ hc).mpr
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3]

theorem retreat_copy (θ : ℝ) (h : θ ∈ sector) (k : Index) (hk : lat k ≠ 0)
    (w : ℂ) (hw : ‖w‖ ≤ 0.006) :
    H θ - 0.00413 ≤ copyRadius (unitVec θ) (w+lat k) := by
  let t := H θ - 0.00413
  have lower := (H_sector _ h).2.1
  have upper := H_short θ h
  have gap : 2 ≤ ‖lat k‖ := (lattice_gap k.1 k.2).resolve_left hk
  have pos : 0 < t := by unfold t; linarith
  have u : t ≤ 1.16 := by unfold t; linarith
  have d : H θ - t = 0.00413 := by unfold t; ring
  have m : t + 0.006 ≤ ‖lat k - (t:ℂ)*unitVec θ‖ := by
    have dot := hex_contains θ h k
    have b : (t + 0.006)^2 ≤ ‖lat k - (t:ℂ)*unitVec θ‖^2 := by
      rw [norm_difference _ _ (unit_norm θ)]
      rcases le_total (scalar (unitVec θ) (lat k)) 1.7 with l|l
      · nlinarith [mul_le_mul_of_nonneg_left l pos.le]
      · have z := mul_le_mul_of_nonneg_right (le_of_eq d.symm) (by linarith : 0 ≤ scalar (unitVec θ) (lat k))
        linarith
    nlinarith [norm_nonneg (lat k - (t:ℂ)*unitVec θ)]
  have f := norm_sub_le_norm_sub_add_norm_sub (lat k) (w+lat k) ((t:ℂ)*unitVec θ)
  rw [show lat k - (w + lat k) = -w by ring,norm_neg] at f
  apply threshold_copy _ _ (unit_norm θ) t pos.le (by linarith)
  linarith

theorem short_dot (r a θ : ℝ) :
    scalar (unitVec θ) (unitVec a*(r:ℂ)) = r*cos (a-θ) := by
  unfold scalar unitVec
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_im,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,cos_sub]
  ring

theorem rear_loss (r a θ : ℝ) (hr : 0 < r) (hs : r ≤ 0.006) (hθ : θ ∈ sector)
    (rear : cos (a-θ) ≤ 0) :
    H θ - 0.00413 ≤ radius (r:ℂ) (a,θ) ∧
    cap θ - 0.0048 ≤ rayLoss (r:ℂ) (a,θ) := by
  have t := H_short θ hθ
  have l := (H_sector _ hθ).2.1
  have z : H θ - 0.00413 ≤ radius (r:ℂ) (a,θ) := by
    apply le_ciInf
    intro k
    change _ ≤ copyRadius (unitVec θ) (unitVec a*(r:ℂ)+lat k)
    by_cases hk : lat k = 0
    · rw [hk,add_zero,copyRadius,short_dot,if_neg (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le rear))]
      linarith
    apply retreat_copy θ hθ k hk
    rw [norm_mul,unit_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact hs
  refine ⟨z,?_⟩
  have v := pow_le_pow_left₀ (by linarith : 0 ≤ H θ - 0.00413)
    (le_min z (show H θ - 0.00413 ≤ H θ by linarith)) 2
  rw [cap_area _ hθ]
  unfold rayLoss
  apply le_max_of_le_right
  dsimp only
  linarith

theorem front_zero (r a θ : ℝ) (hr : 0 < r) (hs : r ≤ 0.006)
    (front : 0.003 < cos (a-θ)) : kernel (r:ℂ) (a,θ) = 0 := by
  have dist : ‖unitVec a*(r:ℂ)-unitVec θ‖ < 1 := by
    have d := norm_difference (unitVec a*(r:ℂ)) (unitVec θ) (unit_norm _) 1
    rw [Complex.ofReal_one,one_mul,short_dot,norm_mul,unit_norm,one_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hr] at d
    nlinarith [mul_lt_mul_of_pos_left front hr,mul_le_mul_of_nonneg_left hs hr.le]
  have hit := below_one r a θ (0,0) (by simpa [lat,lattice] using dist)
  simp only [kernel,if_neg (not_le.mpr hit)]
end Disk13
