import Disk13.Cells
/-! Supporting local calculations for the two outstanding integration problems. -/
noncomputable section
namespace Disk13
open Real Finset

/-- If some copy is no farther from the ray point than the origin, then
its radial bisector is no farther out than that point. -/
theorem bisector_le (e w : ℂ) (he : ‖e‖ = 1) (hw : w ≠ 0)
    (t : ℝ) (ht : 1 ≤ t) (near : ‖w-(t:ℂ)*e‖ ≤ t) : copyRadius e w ≤ t := by
  have h : ‖w‖^2 ≤ 2*t*scalar e w := by
    nlinarith [norm_difference w e he t,norm_nonneg (w-(t:ℂ)*e)]
  have dot : 0 < scalar e w := by
    by_contra! hle
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hw)]
  rw [copyRadius,if_pos dot]
  exact le_trans (min_le_right _ _) ((div_le_iff₀ (by positivity)).mpr (by linarith))

theorem ray_at_cell (v : ℂ) (z : Ang) (t : ℝ) (ht : 1 ≤ t) (k : ℤ × ℤ)
    (ne : unitVec z.1 * v + lattice k.1 k.2 ≠ 0)
    (near : ‖unitVec z.1 * v + lattice k.1 k.2 - (t:ℂ)*unitVec z.2‖ ≤ t) :
    rayLoss v z ≤ (t^2-1)/2 := by
  let f := fun k : ℤ × ℤ => copyRadius (unitVec z.2) (unitVec z.1*v + lattice k.1 k.2)
  have lb : BddBelow (Set.range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨j,rfl⟩
    unfold f copyRadius
    split
    · exact le_min (by norm_num) (by positivity)
    · norm_num
  have h : radius v z ≤ t :=
    (ciInf_le lb k).trans (bisector_le _ _ (unit_norm _) ne t ht near)
  have a : 0 ≤ min (radius v z) (H z.2) := le_min (radius_nonneg _ _) (le_max_left _ _)
  have b : min (radius v z) (H z.2) ≤ t := (min_le_left _ _).trans h
  exact max_le (by nlinarith) (by nlinarith)

/-- The maximum radial loss leaves at most the complementary outer
annulus in a farthest cell. Here the radial area coordinate is (t²-1)/2. -/
theorem radial_cut (p : Cloud) (s : Finset Idx) (i : Idx) (z : Ang)
    (t : ℝ) (ht : 1 ≤ t)
    (neighbors : ∀ j ∈ s.erase i, ∃ k : ℤ × ℤ,
      unitVec z.1 * (p j-p i) + lattice k.1 k.2 ≠ 0 ∧
      ‖unitVec z.1 * (p j-p i) + lattice k.1 k.2 - (t:ℂ)*unitVec z.2‖ ≤ t) :
    losses p s i z ≤ (t^2-1)/2 := by
  unfold losses
  split
  · refine sup'_le _ _ fun j hj => ?_
    obtain ⟨k,ne,near⟩ := neighbors j hj
    exact ray_at_cell _ _ _ ht k ne near
  · nlinarith

theorem hex_side (t θ : ℝ) (ht : 1 ≤ t) (hθ : θ ∈ Set.Icc (-(π/6)) (π/6))
    (side : t ≤ ‖(2:ℂ)-(t:ℂ)*unitVec θ‖) : t ≤ H θ := by
  have h := norm_difference 2 (unitVec θ) (unit_norm θ) t
  have dot : scalar (unitVec θ) 2 = 2*cos θ := by
    norm_num [unitVec,scalar,←Complex.ofReal_cos]
    ring
  rw [dot] at h
  norm_num at h
  have c : 0 < cos θ := cos_pos_of_mem_Ioo (sector_mem hθ)
  have tc : t*cos θ ≤ 1 := by nlinarith
  have b : 1/2 < cos θ := by
    have d : -(0.524:ℝ) ≤ θ ∧ θ ≤ 0.524 := by constructor <;> linarith [hθ.1,hθ.2,pi_lt_d20]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=θ),d.1,d.2]
  exact le_max_of_le_right (le_min (by nlinarith) ((le_div_iff₀ c).mpr tc))

/-- Two-sided dot-product bound in Section 4. D and C are exact midpoint
dot and perpendicular dot products. The corresponding rounded quantities
are D0 and C0. The error 3.5e-6 in each follows from 2.32 × 1.5e-6. -/
theorem dot_enclosure (D C D0 C0 t s : ℝ) (hs : |t| ≤ s) (small : s ≤ 0.1)
    (hd : |D| ≤ 2.32) (ed : |D-D0| ≤ 0.0000035) (ec : |C-C0| ≤ 0.0000035) :
    |cos t * D + sin t * C - D0| ≤ 0.000006 + 2*s^2 + s*|C0| := by
  have ps := (abs_nonneg t).trans hs
  have a : |cos t - 1| ≤ s^2/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=t),sq_abs t,abs_nonneg t]
  have b := mul_le_mul a hd (abs_nonneg _) (by positivity)
  rw [←abs_mul] at b
  have c : |C| ≤ |C0| + 0.0000035 := by
    linarith [abs_sub_abs_le_abs_sub C C0]
  have d := mul_le_mul (Real.abs_sin_le_abs.trans hs) c (abs_nonneg _) ps
  rw [←abs_mul] at d
  have e : cos t * D + sin t * C - D0 = (cos t-1)*D + sin t*C + (D-D0) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  nlinarith [abs_add_le ((cos t-1)*D) (sin t*C),sq_nonneg s]
end Disk13
