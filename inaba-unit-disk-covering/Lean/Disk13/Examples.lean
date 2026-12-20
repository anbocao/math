import Disk13.Nearest
/-! End-to-end checks of the two alternatives at genuine angular/radial boxes. -/
noncomputable section
namespace Disk13
open Real Finset

theorem exclusion_leaf :
    Leaf 0.99 1.01 (-0.01) 0.01 (-0.01) 0.01 0 := by
  refine ⟨1,1,0.03,0.01,?_,?_,Or.inl ⟨le_rfl,(0,0),?_,?_⟩⟩
  · norm_num [outerError,midPoint,halfWidth,centre,unitVec]
  · norm_num [halfWidth,centre,unitVec]
  · simp only [nearIndices,mem_product,mem_Icc]; norm_num
  · norm_num [lat,lattice]

def sampleV : ℂ := unitVec (11*π/6) * (1.1:ℂ)
def sampleE : ℂ := unitVec (π/6)

theorem sample_data :
    sampleE.re = √3/2 ∧
    (sampleV+lat (0,0)-((1.05:ℝ):ℂ)*sampleE).re = √3/40 ∧
    (sampleV+lat (0,0)-((1.05:ℝ):ℂ)*sampleE).im = -43/40 := by
  have h : unitVec (11*π/6) = unitVec (-(π/6)) := by
    rw [show 11*π/6 = -(π/6)+2*π by ring,unit_period]
  unfold sampleV sampleE
  rw [h]
  simp only [unitVec,cos_neg,sin_neg,cos_pi_div_six,sin_pi_div_six,
    lat,lattice,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im]
  norm_num
  ring

theorem negative_box : BoxProof sampleV sampleE 0.003 0.002 (-0.0026) := by
  have hs : √3 ≤ 1.74 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  obtain ⟨a,b,c⟩ := sample_data
  refine Or.inr ⟨0.02,1.05,by norm_num,Or.inl (by norm_num),by norm_num,by norm_num,
    Or.inr ⟨by rw [a]; linarith,one_witness _ _ _ _ _ (0,0) ?_ ?_⟩,by norm_num [eroded]⟩
  · unfold Hex
    rw [b,c,abs_of_nonneg (by positivity : (0:ℝ) ≤ √3/40),
      abs_of_nonpos (by nlinarith [sqrt_nonneg 3] : √3*(-43/40) ≤ 0)]
    constructor <;> linarith
  · apply le_trans _ (Complex.abs_im_le_norm _)
    rw [c]; norm_num

theorem negative_leaf :
    Leaf 1.099 1.101 (11*π/6-0.001) (11*π/6+0.001) (π/6-0.002) (π/6) (-0.0026) := by
  refine ⟨sampleV,sampleE,0.003,0.002,?_,?_,negative_box⟩
  · have a : centre (11*π/6-0.001) (11*π/6+0.001) = 11*π/6 := by unfold centre; ring
    have b : centre 1.099 1.101 = 1.1 := by norm_num [centre]
    unfold midPoint sampleV
    rw [a,b,show ((1.1:ℝ):ℂ) = 1.1 by norm_num,sub_self,norm_zero]
    unfold outerError halfWidth
    linarith
  · unfold sampleE
    apply le_trans (add_le_add_left (chord_le _ _) _)
    unfold halfWidth centre
    rw [abs_of_nonpos (by linarith : (π / 6 - 0.002 + π / 6) / 2 - π / 6 ≤ 0)]
    linarith
end Disk13
