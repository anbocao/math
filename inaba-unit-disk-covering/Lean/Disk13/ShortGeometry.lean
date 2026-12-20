import Disk13.Reduction
/-! Uniform bound near a lattice coincidence. We work on the single sector. -/
noncomputable section
namespace Disk13
open Real MeasureTheory

theorem lat_sq (m n : ℤ) :
    ‖lattice m n‖^2 = 4*((m:ℝ)^2 + m*n + (n:ℝ)^2) := by
  norm_num [lattice,Complex.sq_norm,Complex.normSq_apply]
  linarith only [congrArg (fun x : ℝ => (n:ℝ)^2*x) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]

theorem lat_dot (θ : ℝ) (m n : ℤ) :
    scalar (unitVec θ) (lattice m n) = cos θ * (2*m+n) + n*(sin θ*√3) := by
  norm_num [scalar,unitVec,lattice,←Complex.ofReal_sin,←Complex.ofReal_cos]
  ring

theorem tan_H (θ : ℝ) (h : θ ∈ sector) : H θ ^ 2 = 1 + tan θ ^ 2 := by
  have c := (cos_pos_of_mem_Ioo (sector_mem h)).ne'
  rw [(H_sector _ h).1,tan_eq_sin_div_cos]
  field_simp
  linarith [sin_sq_add_cos_sq θ]

theorem sector_sin (θ : ℝ) (h : θ ∈ sector) :
    -cos θ ≤ sin θ*√3 ∧ sin θ*√3 ≤ cos θ := by
  have h₁ := (sector_mem h).1
  have h₂ := (sector_mem h).2
  have a := Real.sin_le_sin_of_le_of_le_pi_div_two h₁.le (by linarith [pi_pos]) h.2
  have b := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h₂.le h.1
  rw [sin_pi_div_six] at a
  rw [sin_neg,sin_pi_div_six] at b
  have u : (sin θ*√3)^2 ≤ cos θ ^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    nlinarith [sin_sq_add_cos_sq θ]
  constructor <;> nlinarith [cos_pos_of_mem_Ioo (sector_mem h)]

theorem hex_contains (θ : ℝ) (h : θ ∈ sector) (k : Index) :
    2 * H θ * scalar (unitVec θ) (lat k) ≤ ‖lat k‖^2 := by
  obtain ⟨m,n⟩ := k
  have hc := cos_pos_of_mem_Ioo (sector_mem h)
  have A : m+n ≤ m^2+m*n+n^2 := by
    have a : m*(m-1) ≥ 0 := by rcases le_or_gt m 0 with l|l <;> nlinarith
    have b : n*(n-1) ≥ 0 := by rcases le_or_gt n 0 with l|l <;> nlinarith
    have c : (m+n)*(m+n-1) ≥ 0 := by rcases le_or_gt (m+n) 0 with l|l <;> nlinarith
    have e : 2*(m^2+m*n+n^2-(m+n)) = m*(m-1)+n*(n-1)+(m+n)*(m+n-1) := by ring
    linarith
  have B : m ≤ m^2+m*n+n^2 := by
    have a : m*(m-1) ≥ 0 := by rcases le_or_gt m 0 with l|l <;> nlinarith
    have b : n*(n+1) ≥ 0 := by rcases le_or_gt 0 n with l|l <;> nlinarith
    have c : (m+n)*(m+n-1) ≥ 0 := by rcases le_or_gt (m+n) 0 with l|l <;> nlinarith
    linarith [sq_nonneg n]
  have A' : (m:ℝ)+n ≤ (m:ℝ)^2+m*n+(n:ℝ)^2 := by exact_mod_cast A
  have B' : (m:ℝ) ≤ (m:ℝ)^2+m*n+(n:ℝ)^2 := by exact_mod_cast B
  unfold lat
  rw [(H_sector _ h).1,lat_dot,lat_sq]
  field_simp
  obtain ⟨l,r⟩ := sector_sin θ h
  rcases le_total 0 (n:ℝ) with hn|hn
  · linarith [mul_le_mul_of_nonneg_left A' hc.le,mul_le_mul_of_nonneg_left r hn]
  · linarith [mul_le_mul_of_nonneg_left B' hc.le,mul_le_mul_of_nonpos_left l hn]

def cut (θ : ℝ) : ℝ := min 1.022 (H θ)
theorem cut_range (θ : ℝ) (h : θ ∈ sector) : 1 ≤ cut θ ∧ cut θ ≤ 1.022 ∧ cut θ ≤ H θ :=
  ⟨le_min (by norm_num) (H_sector θ h).2.1,min_le_left _ _,min_le_right _ _⟩

theorem safe_copy (θ : ℝ) (h : θ ∈ sector) (k : Index) (hk : lat k ≠ 0)
    (w : ℂ) (hw : ‖w‖ ≤ 0.001) :
    cut θ - 0.00055 ≤ copyRadius (unitVec θ) (w+lat k) := by
  let t := cut θ - 0.00055
  obtain ⟨lower,upper,outer⟩ := cut_range θ h
  have gap : 2 ≤ ‖lat k‖ := (lattice_gap k.1 k.2).resolve_left hk
  have pos : 0 < t := by unfold t; linarith
  have m : t + 0.001 ≤ ‖lat k - (t:ℂ)*unitVec θ‖ := by
    have e := norm_difference (lat k) (unitVec θ) (unit_norm θ) t
    have dot := hex_contains θ h k
    have b : (t + 0.001)^2 ≤ ‖lat k - (t:ℂ)*unitVec θ‖^2 := by
      rw [e]
      rcases le_total (scalar (unitVec θ) (lat k)) 1.9 with l|l
      · have u : t ≤ 1.022 := by unfold t; linarith
        nlinarith [mul_le_mul_of_nonneg_left l pos.le]
      · have d : 0.00055 ≤ H θ-t := by unfold t; linarith
        have u := mul_le_mul d l (by norm_num) (by linarith)
        have v : t ≤ 1.022 := by unfold t; linarith
        linarith
    nlinarith [norm_nonneg (lat k - (t:ℂ)*unitVec θ)]
  have f := norm_sub_le_norm_sub_add_norm_sub (lat k) (w+lat k) ((t:ℂ)*unitVec θ)
  rw [show lat k - (w + lat k) = -w by ring,norm_neg] at f
  have q : t ≤ ‖w + lat k - (t:ℂ)*unitVec θ‖ := by linarith
  unfold copyRadius
  split
  · rename_i hd
    refine le_min (by linarith) ((le_div_iff₀ (by positivity)).mpr ?_)
    change t * _ ≤ _
    nlinarith [norm_difference (w+lat k) (unitVec θ) (unit_norm θ) t]
  · linarith
end Disk13
