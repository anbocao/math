import Disk13.Bounded
/-! A geometric certificate for a whole box. v,e are nominal vectors, d,b
bound the Euclidean displacement in each. The two witnesses are a copy
strictly inside the disk, or a price bound and a lower bound q on the cut.
The latter may default to zero. -/
noncomputable section
namespace Disk13
open Real Finset

def eroded (q : ℝ) := max 0 ((q^2-1)/2)

def BoxProof (v e : ℂ) (d b cost : ℝ) : Prop :=
  (0 ≤ cost ∧ ∃ k ∈ nearIndices, ‖v+lat k-e‖+d+b < 1) ∨
  ∃ P q : ℝ, 0 ≤ P ∧
    (1/50 ≤ P ∨ (0 ≤ e.re-b ∧ 1 ≤ (1+2*P)*(e.re-b)^2)) ∧
    0 ≤ q ∧ q ≤ 2 ∧
    (q = 0 ∨ (q*(e.re+b) ≤ 1 ∧
      ∀ k ∈ nearIndices, q+d+q*b ≤ ‖v+lat k-(q:ℂ)*e‖)) ∧
    max (P-eroded q) ((P-eroded q)/12) ≤ cost

theorem threshold_copy (e w : ℂ) (hu : ‖e‖ = 1) (q : ℝ)
    (hq : 0 ≤ q) (hq2 : q ≤ 2) (far : q ≤ ‖w-(q:ℂ)*e‖) :
    q ≤ copyRadius e w := by
  unfold copyRadius
  split
  · rename_i h
    refine le_min hq2 ((le_div_iff₀ (by positivity)).mpr ?_)
    have y := pow_le_pow_left₀ hq far 2
    rw [norm_difference w e hu] at y
    linarith
  exact hq2

theorem below_one (r a t : ℝ) (k : Index)
    (h : ‖unitVec a*(r:ℂ)+lat k-unitVec t‖ < 1) :
    radius (r:ℂ) (a,t) < 1 := by
  let v := unitVec a*(r:ℂ)
  let f := fun j : Index => copyRadius (unitVec t) (v+lat j)
  have lb : BddBelow (Set.range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨j,rfl⟩
    unfold f copyRadius
    split
    · exact le_min (by norm_num) (by positivity)
    · norm_num
  apply lt_of_le_of_lt (ciInf_le lb k)
  have m := norm_difference (v+lat k) (unitVec t) (unit_norm t) 1
  rw [Complex.ofReal_one,one_mul] at m
  change ‖v+lat k-unitVec t‖ < 1 at h
  have d : ‖v+lat k‖^2 < 2*scalar (unitVec t) (v+lat k) := by
    nlinarith [norm_nonneg (v+lat k-unitVec t)]
  have pos : 0 < scalar (unitVec t) (v+lat k) := by nlinarith [sq_nonneg ‖v+lat k‖]
  rw [show f k = _ from rfl]
  unfold f copyRadius
  rw [if_pos pos]
  exact lt_of_le_of_lt (min_le_right _ _) ((div_lt_iff₀ (by positivity)).mpr (by linarith))

theorem unit_re_close (t : ℝ) (e : ℂ) (b : ℝ) (he : ‖unitVec t-e‖ ≤ b) :
    e.re-b ≤ cos t ∧ cos t ≤ e.re+b := by
  have h := abs_le.mp ((Complex.abs_re_le_norm (unitVec t-e)).trans he)
  simp only [Complex.sub_re,unitVec,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im] at h
  constructor <;> linarith

theorem bound_price (t : ℝ) (ht : t ∈ sector) (e : ℂ) (b P : ℝ)
    (he : ‖unitVec t-e‖ ≤ b) (hn : 0 ≤ P)
    (h : 1/50 ≤ P ∨ (0 ≤ e.re-b ∧ 1 ≤ (1+2*P)*(e.re-b)^2)) :
    price t ≤ P := by
  rcases h with h|⟨lo,h⟩
  · exact (min_le_left _ _).trans h
  have h1 := pow_le_pow_left₀ lo (unit_re_close _ _ _ he).1 2
  have h2 := h.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hc := cos_pos_of_mem_Ioo (sector_mem ht)
  have h3 : 1 / cos t ^2 ≤ 1+2*P := (div_le_iff₀ (by positivity)).mpr h2
  have h4 := tan_H t ht
  rw [(H_sector _ ht).1,div_pow,one_pow] at h4
  exact (min_le_right _ _).trans (by linarith)
end Disk13
