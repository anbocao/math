import Disk13.Counting
/-! Euclidean implications used by the repaired Taylor-grid checker, in real
units. The arithmetic production of the inputs by C++ is outside these proofs. -/
noncomputable section
namespace Disk13
open Real

theorem norm_difference (w e : ℂ) (he : ‖e‖ = 1) (t : ℝ) :
    ‖w-(t:ℂ)*e‖^2 = ‖w‖^2 - 2*t*scalar e w + t^2 := by
  have e2 : e.re*e.re + e.im*e.im = 1 := by
    rw [←Complex.normSq_apply,Complex.normSq_eq_norm_sq,he]
    norm_num
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,scalar]
  linarith only [congrArg (fun z : ℝ => t^2*z) e2]

/-- To discard the whole arc one needs a LOWER bound on the dot product. -/
theorem exclude (e w q : ℂ) (he : ‖e‖ = 1) (d Bminus : ℝ)
    (hd : d < 1) (perturb : ‖q-w‖ ≤ d) (lo : Bminus ≤ scalar e w)
    (test : ‖w‖^2 - 2*Bminus < -2*d) : ‖q-e‖ < 1 := by
  have m := norm_difference w e he 1
  simp only [Complex.ofReal_one,one_mul] at m
  have c : ‖w-e‖ < 1-d := by nlinarith [sq_nonneg d]
  have tr : ‖q-e‖ ≤ ‖q-w‖ + ‖w-e‖ := norm_sub_le_norm_sub_add_norm_sub q w e
  linarith

/-- An upper bound on the dot product alone cannot establish this test.
This counterexample even has zero perturbation and two unit vectors. -/
theorem old_implication_false :
    ∃ (e w : ℂ) (B d : ℝ), ‖e‖ = 1 ∧ 0 ≤ d ∧ d < 1 ∧ scalar e w ≤ B ∧
       ‖w‖^2 - 2*B < -2*d ∧ 1 ≤ ‖w-e‖ := by
  refine ⟨1,Complex.I,1,0,by simp,by norm_num,by norm_num,?_,?_,?_⟩
  · norm_num [scalar]
  · norm_num
  · have m : ‖Complex.I-1‖^2 = 2 := by
      norm_num [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [norm_nonneg (Complex.I-1)]

/-- For a positive candidate extension z the UPPER dot product bound is right. -/
theorem extension (e w q : ℂ) (he : ‖e‖ = 1) (d Bplus z t : ℝ)
    (perturb : ‖q-w‖ ≤ d) (hi : scalar e w ≤ Bplus)
    (den : 0 < Bplus+d) (zok : z ≤ (‖w‖^2 - 2*Bplus - 2*d - d^2)/(2*(Bplus+d)))
    (ht : 1 ≤ t) (ht' : t ≤ 1+z) : t ≤ ‖q-(t:ℂ)*e‖ := by
  have hd := (norm_nonneg _).trans perturb
  rw [le_div_iff₀ (by linarith : 0 < 2*(Bplus+d))] at zok
  have ext : (t+d)^2 ≤ ‖w-(t:ℂ)*e‖^2 := by
    rw [norm_difference w e he t]
    nlinarith [mul_le_mul_of_nonneg_right hi (show 0 ≤ t by linarith),
      mul_le_mul_of_nonneg_right ht' den.le]
  have m : t+d ≤ ‖w-(t:ℂ)*e‖ := by nlinarith [norm_nonneg (w-(t:ℂ)*e)]
  have tr := norm_sub_le_norm_sub_add_norm_sub w q ((t:ℂ)*e)
  rw [norm_sub_rev w q] at tr
  linarith

theorem charge_upper (p l P m : ℝ) (hp : p ≤ P) (hn : 0 ≤ P)
    (hl : m ≤ l) : charge p l ≤ max (P-m) ((P-m)/12) := by
  unfold charge
  split
  · exact max_le_max (by linarith) (by linarith)
  · exact le_max_of_le_left (by linarith)
end Disk13
