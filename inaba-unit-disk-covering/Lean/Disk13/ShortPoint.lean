import Disk13.RotateKernel
noncomputable section
namespace Disk13
open Real MeasureTheory

theorem narrow_cos (x : ℝ) (lo : -(π/6) ≤ x) (hi : x ≤ 2*π+π/6)
    (p : 0 < cos x) (q : cos x ≤ 0.0005) :
    x ∈ Set.Icc (π/2-0.001) (π/2+0.001) ∨ x ∈ Set.Icc (3*π/2-0.001) (3*π/2+0.001) := by
  have y : 0.0005 < cos (π/2-0.001) := by
    rw [cos_pi_div_two_sub]
    have e := sin_bound (x:=0.001) (by norm_num)
    norm_num [abs_le,abs_of_pos] at e
    linarith
  have h (z : ℝ) (l : -(π/6) ≤ z) (u : z ≤ π) (b : 0 < cos z) (c : cos z ≤ 0.0005) :
      π/2-0.001 ≤ z ∧ z ≤ π/2 := by
    have pos : 0 ≤ z := by
      by_contra! neg
      have m := cos_le_cos_of_nonneg_of_le_pi (x:=-z) (y:=π/2-0.001)
        (by linarith) (by linarith [pi_pos]) (by linarith [pi_gt_d20])
      rw [cos_neg] at m
      linarith
    constructor
    · by_contra! ne
      linarith [cos_le_cos_of_nonneg_of_le_pi pos (by linarith [pi_pos] : π/2-0.001 ≤ π) ne.le]
    · by_contra! ne
      have d := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π/2 by positivity) u ne.le
      rw [cos_pi_div_two] at d
      linarith
  rcases le_total x π with hx|hx
  · have d := h x lo hx p q
    left; exact ⟨d.1, by linarith [d.2]⟩
  · have d := h (2*π-x) (by linarith) (by linarith) (by rwa [cos_two_pi_sub]) (by rwa [cos_two_pi_sub])
    right; exact ⟨by linarith [d.2],by linarith [d.1]⟩

theorem cap_lower (θ : ℝ) (h : θ ∈ sector) (ho : θ ∉ Set.Icc (-0.22:ℝ) 0.22) :
    cut θ = 1.022 := by
  have m : (0.22:ℝ)^2 ≤ tan θ ^ 2 := by
    by_cases b : 0 ≤ θ
    · have a := le_tan b (sector_mem h).2
      have t : 0.22 < θ := lt_of_not_ge fun e => ho ⟨by linarith,e⟩
      nlinarith
    · have a := le_tan (x:=-θ) (by linarith) (by linarith [(sector_mem h).1])
      rw [tan_neg] at a
      have t : θ < -0.22 := lt_of_not_ge fun e => ho ⟨e,by linarith⟩
      nlinarith
  exact min_eq_left (by nlinarith [tan_H θ h,(H_sector θ h).2.1])

theorem price_le_cut (θ : ℝ) (h : θ ∈ sector) : price θ ≤ ((cut θ)^2 - 1)/2 := by
  by_cases b : 1.022 ≤ H θ
  · rw [cut,min_eq_left b]
    exact le_trans (min_le_left _ _) (by norm_num)
  · rw [cut,min_eq_right (le_of_not_ge b),tan_H θ h]
    exact le_trans (min_le_right _ _) (by linarith)

theorem short_loss (r a θ : ℝ) (hr : 0 < r) (hs : r ≤ 0.001) (hθ : θ ∈ sector)
    (pass : 1 ≤ radius (r:ℂ) (a,θ)) :
    (0 < cos (a-θ) ∧ cos (a-θ) ≤ 0.0005) ∨
    ((cut θ-0.00055)^2-1)/2 ≤ rayLoss (r:ℂ) (a,θ) := by
  let w := unitVec a*(r:ℂ)
  have nw : ‖w‖ = r := by
    rw [show w = _ from rfl]
    simp only [w,norm_mul,unit_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hd : scalar (unitVec θ) w = r*cos (a-θ) := by
    unfold w scalar unitVec
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_im,Complex.add_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,cos_sub]
    ring
  by_cases pos : 0 < scalar (unitVec θ) w
  · left
    have d : 1 ≤ copyRadius (unitVec θ) w := by
      let f := fun k : Index => copyRadius (unitVec θ) (w+lat k)
      have lb : BddBelow (Set.range f) := by
        refine ⟨0,?_⟩
        rintro _ ⟨k,rfl⟩
        unfold f copyRadius
        split
        · exact le_min (by norm_num) (by positivity)
        · norm_num
      have b : 1 ≤ f (0,0) := pass.trans (ciInf_le lb (0,0))
      simpa [f,lat,lattice] using b
    rw [copyRadius,if_pos pos,nw] at d
    have k := (le_div_iff₀ (by positivity : 0 < 2*scalar (unitVec θ) w)).mp (le_min_iff.mp d).2
    rw [hd] at pos k
    constructor <;> nlinarith
  right
  obtain ⟨l,u,b⟩ := cut_range θ hθ
  have lo : cut θ - 0.00055 ≤ radius (r:ℂ) (a,θ) := by
    apply le_ciInf
    intro k
    change _ ≤ copyRadius (unitVec θ) (w+lat k)
    by_cases hk : lat k = 0
    · rw [hk,add_zero,copyRadius,if_neg pos]; linarith
    exact safe_copy θ hθ k hk w (nw.le.trans hs)
  have eq : cut θ-0.00055 ≤ min (radius (r:ℂ) (a,θ)) (H θ) := le_min lo (by linarith)
  unfold rayLoss
  apply le_max_of_le_right
  dsimp only
  nlinarith
end Disk13
