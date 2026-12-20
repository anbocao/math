import Disk13.Fast

/-! A uniform midpoint estimate for the angular and radial subdivision.
All lengths before the final rescaling are in millionths of a unit. -/
noncomputable section
namespace Disk13.Fast
open Real

private theorem scaled_chord (X Y t u : ℝ) :
    ‖unitVec t * (X:ℂ) - unitVec u * (Y:ℂ)‖^2 =
      (X-Y)^2 + X*Y*‖unitVec t-unitVec u‖^2 := by
  have h := norm_difference (unitVec t) (unitVec u) (unit_norm u) 1
  rw [Complex.ofReal_one,one_mul,unit_norm] at h
  have d : scalar (unitVec u) (unitVec t*(X:ℂ)) = X*scalar (unitVec u) (unitVec t) := by
    simp only [scalar,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [mul_comm (unitVec u) (Y:ℂ),norm_difference _ _ (unit_norm _),norm_mul,unit_norm,one_mul,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,d,h]
  ring

private theorem turn_error (h b n d : ℝ) (hn : 0 < n)
    (test : (12*n*h*10000)^2 + (b*31416)^2 ≤ (12*n*d*10000)^2) :
    h^2 + b^2 * (π/(12*n))^2 ≤ d^2 := by
  have p : π/(12*n) ≤ 3.1416/(12*n) := by
    exact div_le_div_of_nonneg_right (by linarith [pi_lt_d20]) (by positivity)
  have q := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ π/(12*n)) p 2
  apply (add_le_add_left (mul_le_mul_of_nonneg_left q (sq_nonneg b)) _).trans
  field_simp
  linarith only [test]

private theorem turn_distance (X Y t u h b n d : ℝ) (hn : 0 < n)
    (hx : 0 ≤ X ∧ X ≤ b) (hy : 0 ≤ Y ∧ Y ≤ b) (hs : |X-Y| ≤ h)
    (ht : |t-u| ≤ π/(12*n)) (hd : 0 ≤ d)
    (test : (12*n*h*10000)^2 + (b*31416)^2 ≤ (12*n*d*10000)^2) :
    ‖unitVec t * (X:ℂ) - unitVec u * (Y:ℂ)‖ ≤ d := by
  apply (sq_le_sq₀ (norm_nonneg _) hd).mp
  rw [scaled_chord]
  apply le_trans _ (turn_error h b n d hn test)
  have hs' := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hs'
  have hl : X*Y ≤ b^2 := by
    rw [sq]; exact mul_le_mul hx.2 hy.2 hy.1 (hx.1.trans hx.2)
  exact add_le_add hs' (mul_le_mul hl (pow_le_pow_left₀ (norm_nonneg _)
    ((chord_le _ _).trans ht) 2) (sq_nonneg _) (sq_nonneg _))

private theorem fixed_round (r i : ℤ) :
    |(i:ℝ)/10000000000 * r - ((r*i/10000000000 : ℤ):ℝ)| ≤ 1 := by
  have h0 : 0 ≤ r*i-10000000000*(r*i/10000000000) ∧
      r*i-10000000000*(r*i/10000000000) ≤ 10000000000 := by omega
  have h : 0 ≤ (r:ℝ)*i-10000000000*((r*i/10000000000:ℤ):ℝ) ∧
      (r:ℝ)*i-10000000000*((r*i/10000000000 : ℤ):ℝ) ≤ 10000000000 := by exact_mod_cast h0
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

private def scaledVec (x y : ℤ) : ℂ := ((x:ℝ):ℂ) + ((y:ℝ):ℂ) * Complex.I

private theorem rounding (r i j : ℤ) (u : ℝ) (hr : 0 ≤ r ∧ r ≤ 48000000)
    (he : ‖unitVec u - ((i:ℝ)/10000000000:ℝ) - ((j:ℝ)/10000000000:ℝ)*Complex.I‖ ≤ 0.00000000021) :
    ‖unitVec u * ((r:ℝ):ℂ) - scaledVec (r*i/10000000000) (r*j/10000000000)‖ ≤ 2 := by
  let v : ℂ := ((i:ℝ)/10000000000:ℝ) + ((j:ℝ)/10000000000:ℝ)*Complex.I
  have u0 : (0:ℝ) ≤ r := by exact_mod_cast hr.1
  have ub : (r:ℝ) ≤ 48000000 := by exact_mod_cast hr.2
  have d : ‖unitVec u - v‖ ≤ 0.00000000021 := by unfold v; rw [←sub_sub]; exact he
  apply (norm_sub_le_norm_sub_add_norm_sub _ (v*((r:ℝ):ℂ)) _).trans
  rw [←sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg u0]
  have a := mul_le_mul d ub u0 (by norm_num : (0:ℝ) ≤ 0.00000000021)
  have b : ‖v*((r:ℝ):ℂ) - scaledVec (r*i/10000000000) (r*j/10000000000)‖ ≤ 1.5 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1.5)).mp
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      v,scaledVec,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,
      zero_add,add_zero,sub_zero]
    have z (k : ℤ) := pow_le_pow_left₀ (abs_nonneg _) (fixed_round r k) 2
    simp only [sq_abs] at z
    linarith only [z i,z j]
  linarith only [a,b]

theorem outer_y_bound (r i j : ℤ) (u : ℝ) (hr : 0 ≤ r ∧ r ≤ 48000000)
    (he : ‖unitVec u - ((i:ℝ)/10000000000:ℝ) - ((j:ℝ)/10000000000:ℝ)*Complex.I‖ ≤ 0.00000000021) :
    |r*j/10000000000| ≤ 49000000 := by
  let w := scaledVec (r*i/10000000000) (r*j/10000000000)
  have q : ‖unitVec u * ((r:ℝ):ℂ) - w‖ ≤ 2 := rounding _ _ _ _ hr he
  rw [norm_sub_rev] at q
  have n := (norm_sub_norm_le _ _).trans q
  rw [norm_mul,unit_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ (r:ℝ) by exact_mod_cast hr.1)] at n
  have h := Complex.abs_im_le_norm w
  have e : w.im=((r*j/10000000000:ℤ):ℝ) := by simp [w,scaledVec]
  rw [e] at h
  have u' : (r:ℝ) ≤ 48000000 := by exact_mod_cast hr.2
  exact_mod_cast (show |((r*j/10000000000:ℤ):ℝ)| ≤ 49000000 by linarith only [h,n,u'])

private theorem vec_scale (x y : ℤ) : vec (x,y) * ((S:ℝ):ℂ) = scaledVec x y := by
  simp only [vec,scaledVec,Complex.ofReal_div,S]
  push_cast
  ring

theorem outer_close (a b r h n l i j : ℤ) (R t : ℝ)
    (hs : 0 ≤ a ∧ a ≤ r ∧ r ≤ b ∧ b ≤ 48000000 ∧ r-a ≤ h ∧ b-r ≤ h)
    (hn : 0 < n)
    (hr : (a:ℝ)/S ≤ R ∧ R ≤ (b:ℝ)/S)
    (ht : |t - (2*(l:ℝ)+1)/(12*n)*π| ≤ π/(12*n))
    (he : ‖unitVec ((2*(l:ℝ)+1)/(12*n)*π) - ((i:ℝ)/10000000000:ℝ) -
        ((j:ℝ)/10000000000:ℝ)*Complex.I‖ ≤ 0.00000000021)
    (d:ℤ)
    (hd : 0 ≤ d ∧ (12*n*h*10000)^2 + (b*31416)^2 ≤ (12*n*d*10000)^2) :
    ‖unitVec t * (R:ℂ) - vec (r*i/10000000000,r*j/10000000000)‖ ≤ ((d:ℝ)+2)/S := by
  let u := (2*(l:ℝ)+1)/(12*n)*π
  obtain ⟨h0,ha,hb,hu,h1,h2⟩ := hs
  have spos : (0:ℝ) < S := by norm_num [S]
  have l0 := (div_le_iff₀ spos).mp hr.1
  have l1 := (le_div_iff₀ spos).mp hr.2
  have rr : 0 ≤ r ∧ r ≤ 48000000 := ⟨h0.trans ha,hb.trans hu⟩
  have t1 : (r:ℝ) - a ≤ h := by exact_mod_cast h1
  have t2 : (b:ℝ) - r ≤ h := by exact_mod_cast h2
  have hh : |R*S-r| ≤ (h:ℝ) := abs_le.mpr ⟨by linarith only [l0,t1],by linarith only [l1,t2]⟩
  have e := turn_distance (R*S) r t u h b n d (by exact_mod_cast hn)
    ⟨le_trans (by exact_mod_cast h0) l0,l1⟩ ⟨by exact_mod_cast rr.1,by exact_mod_cast hb⟩
    hh ht (by exact_mod_cast hd.1) (by exact_mod_cast hd.2)
  have f := rounding r i j u rr he
  apply (le_div_iff₀ spos).mpr
  have sz : ‖((S:ℝ):ℂ)‖ = (S:ℝ) := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos spos]
  conv_lhs =>
    rhs
    rw [←sz]
  rw [←norm_mul,sub_mul,mul_assoc,←Complex.ofReal_mul,vec_scale]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add e f)
end Disk13.Fast
