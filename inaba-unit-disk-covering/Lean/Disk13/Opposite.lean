import Disk13.Retreat
noncomputable section
namespace Disk13
open Real MeasureTheory

def innerArc := Set.Icc (-0.23:ℝ) 0.23
def sideArc (a : ℝ) := Set.Icc (a-π/2-0.0031) (a-π/2+0.0031)
def back (θ : ℝ) := (0.0248-cap θ)/12 + toll innerArc 0.0044 θ

theorem rear_bound (r a θ : ℝ) (hr : 0 < r) (hs : r ≤ 0.006) (hθ : θ ∈ sector)
    (rear : cos (a-θ) ≤ 0) : kernel (r:ℂ) (a,θ) ≤ back θ := by
  have loss := (rear_loss r a θ hr hs hθ rear).2
  have cp : cap θ = tan θ ^ 2 / 2 := by rw [cap_area _ hθ,tan_H θ hθ]; ring
  have pr : price θ ≤ 0.02 := (min_le_left _ _).trans (by norm_num)
  have pr' : price θ ≤ cap θ := cp.symm ▸ (min_le_right _ _)
  have nn := toll_nn innerArc (show 0 ≤ (0.0044:ℝ) by norm_num) θ
  unfold back
  simp only [kernel]
  split
  · apply max_le
    · by_cases g : θ ∈ innerArc
      · rw [show toll innerArc 0.0044 θ = 0.0044 from Set.indicator_of_mem g _]
        linarith
      · have c : 0.0248 ≤ cap θ := by
          rw [cp]
          rcases le_total 0 θ with l|l
          · have q := le_tan l (sector_mem hθ).2
            have x : 0.23 < θ := lt_of_not_ge fun e => g ⟨by linarith,e⟩
            nlinarith
          · have q := le_tan (x:=-θ) (by linarith) (by linarith [(sector_mem hθ).1])
            rw [tan_neg] at q
            have x : θ < -0.23 := lt_of_not_ge fun e => g ⟨e,by linarith⟩
            nlinarith
        linarith
    · linarith
  · rename_i off
    rw [loss_off _ _ off] at loss
    linarith

theorem thin_arc (a θ : ℝ) (ha : a ∈ Set.Icc 0 π) (hθ : θ ∈ sector)
    (u : |cos (a-θ)| ≤ 0.003) : θ ∈ sideArc a := by
  have sin : 0.003 < cos (π/2-0.0031) := by
    rw [cos_pi_div_two_sub]
    have e := sin_bound (x:=0.0031) (by norm_num)
    norm_num [abs_le,abs_of_pos] at e
    linarith
  have aux (x : ℝ) (hx : -(π/6) ≤ x) (c : cos x ≤ 0.003) : π/2-0.0031 ≤ x := by
    by_contra! bad
    have z := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x)
      (by linarith [pi_pos] : π/2-0.0031 ≤ π) (abs_le.mpr ⟨by linarith [pi_gt_d20],bad.le⟩)
    rw [cos_abs] at z
    linarith
  have m := abs_le.mp u
  have f := aux (a-θ) (by linarith [ha.1,hθ.2]) m.2
  have b := aux (π-(a-θ)) (by linarith [ha.2,hθ.1]) (by rw [cos_pi_sub]; linarith)
  exact ⟨by linarith,by linarith⟩

theorem front_bound (r a t θ : ℝ) (hr : 0 < r) (hs : r ≤ 0.006)
    (ha : a ∈ Set.Icc 0 π) (hθ : θ ∈ sector) (front : cos (t-θ) = |cos (a-θ)|) :
    kernel (r:ℂ) (t,θ) ≤ toll (sideArc a) 0.02 θ := by
  rcases le_or_gt |cos (a-θ)| 0.003 with h|h
  · have mem := thin_arc _ _ ha hθ h
    rw [show toll (sideArc a) 0.02 θ = 0.02 from Set.indicator_of_mem mem _]
    have l := (ray_bounds (r:ℂ) (t,θ)).1
    have p : price θ ≤ 0.02 := (min_le_left _ _).trans (by norm_num)
    simp only [kernel]
    split
    · apply max_le <;> linarith
    · norm_num
  · rw [front_zero r t θ hr hs (by linarith)]
    exact toll_nn _ (by norm_num) _

theorem paired_pointwise (r a θ : ℝ) (hr : 0 < r) (hs : r ≤ 0.006)
    (ha : a ∈ Set.Icc 0 π) (hθ : θ ∈ sector) :
    kernel (r:ℂ) (a,θ) + kernel (r:ℂ) (a+π,θ) ≤ back θ + toll (sideArc a) 0.02 θ := by
  have g : cos (a+π-θ) = -cos (a-θ) := by rw [show a+π-θ = a-θ+π by ring,cos_add_pi]
  rcases le_total (cos (a-θ)) 0 with h|h
  · exact add_le_add (rear_bound _ _ _ hr hs hθ h)
      (front_bound _ _ _ _ hr hs ha hθ (by rw [g,abs_of_nonpos h]))
  · rw [add_comm (kernel _ _)]
    exact add_le_add (rear_bound _ _ _ hr hs hθ (by linarith))
      (front_bound _ _ _ _ hr hs ha hθ (abs_of_nonneg h).symm)
end Disk13
