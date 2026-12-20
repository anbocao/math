import Disk13.Fast
/-! Interval lower bound for the cap and upper bound for the price,
in integer units of 1/S. The b+3 allowance covers the chord and rounding. -/
namespace Disk13.Fast
open Real

theorem floor_ratio (u d : ℤ) (hd : 0 < d) :
    0 ≤ min S (u*u*S / (2*d*d)) ∧
    ((min S (u*u*S / (2*d*d)) : ℤ):ℝ) / S ≤
      ((u:ℝ)/d)^2 / 2 := by
  have hS : 0 < S := by norm_num [S]
  have dr : 0 < (d:ℝ) := by exact_mod_cast hd
  have sr : 0 < (S:ℝ) := by exact_mod_cast hS
  have hq : 0 < 2*d*d := by positivity
  have hn : 0 ≤ u*u*S := mul_nonneg (mul_self_nonneg _) hS.le
  refine ⟨le_min hS.le (Int.ediv_nonneg hn hq.le),?_⟩
  have z : min S (u*u*S / (2*d*d)) * (2*d*d) ≤ u*u*S :=
    le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hq.le)
      (Int.ediv_mul_le _ hq.ne')
  have g : ((min S (u*u*S / (2*d*d)) : ℤ):ℝ) * (2*(d:ℝ)*d) ≤ (u:ℝ)*u*S := by
    exact_mod_cast z
  field_simp
  linarith

theorem ceil_ratio (u d : ℤ) (hd : 0 < d) :
    let q := 2*d*d
    0 ≤ (u*u*S + q - 1) / q ∧
    ((u:ℝ)/d)^2 / 2 ≤ (((u*u*S + q - 1) / q : ℤ):ℝ) / S := by
  intro q
  have hS : 0 < S := by norm_num [S]
  have dr : 0 < (d:ℝ) := by exact_mod_cast hd
  have sr : 0 < (S:ℝ) := by exact_mod_cast hS
  have hq : 0 < q := by unfold q; positivity
  have hn : 0 ≤ u*u*S := mul_nonneg (mul_self_nonneg _) hS.le
  refine ⟨Int.ediv_nonneg (by omega) hq.le,?_⟩
  have z : u*u*S ≤ q*((u*u*S + q - 1)/q) := by
    have z1 := Int.emod_lt_of_pos (u*u*S+q-1) hq
    have z2 := Int.emod_add_mul_ediv (u*u*S+q-1) q
    omega
  have g : (u:ℝ)*u*S ≤ (2*(d:ℝ)*d)*(((u*u*S + q - 1) / q : ℤ):ℝ) := by
    unfold q at *
    exact_mod_cast z
  field_simp
  linarith

theorem bin_coordinates (x y b : ℤ) (θ t₀ : ℝ) (hθ : θ ∈ sector)
    (hb : 0 ≤ b ∧ b ≤ 100000)
    (he : ‖unitVec t₀ - vec (x,y)‖ ≤ 0.0000021) (ht : |θ-t₀| ≤ (b:ℝ)/S) :
    0 < x-(b+3) ∧
    ((x-(b+3):ℤ):ℝ) ≤ cos θ * S ∧ cos θ * S ≤ ((x+(b+3):ℤ):ℝ) ∧
    ((max 0 (|y|-(b+3)):ℤ):ℝ) ≤ |sin θ| * S ∧
    |sin θ| * S ≤ ((|y|+(b+3):ℤ):ℝ) := by
  have head := (chord_le θ t₀).trans ht
  have v := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add head he)
  have xx := (Complex.abs_re_le_norm _).trans v
  have yy := (Complex.abs_im_le_norm _).trans v
  simp only [unitVec,vec, Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_add,add_zero,sub_zero] at xx yy
  have ss := abs_sub_abs_le_abs_sub (sin θ) ((y:ℝ)/S)
  have tt := abs_sub_abs_le_abs_sub ((y:ℝ)/S) (sin θ)
  rw [abs_sub_comm] at tt
  have ylo := tt.trans yy
  have yhi := ss.trans yy
  rw [abs_div,abs_of_pos (show 0 < (S:ℝ) by norm_num [S])] at ylo yhi
  have cs : 1/2 ≤ cos θ := by
    have g := (H_sector θ hθ).2.2
    rw [(H_sector _ hθ).1, div_le_iff₀ (cos_pos_of_mem_Ioo (sector_mem hθ))] at g
    linarith
  have bmax : (b:ℝ) ≤ 100000 := by exact_mod_cast hb.2
  have m := abs_le.mp xx
  norm_num only [S,Int.cast_ofNat,Int.cast_add,Int.cast_sub,Int.cast_abs,Int.cast_max,Int.cast_zero]
    at m ylo yhi ⊢
  have pos : 0 < (x:ℝ)-((b:ℝ)+3) := by linarith
  refine ⟨by exact_mod_cast pos, by linarith, by linarith, ?_, by linarith⟩
  exact max_le (by positivity) (by linarith)

theorem bin_bounds (x y b : ℤ) (θ t₀ : ℝ) (hθ : θ ∈ sector)
    (hb : 0 ≤ b ∧ b ≤ 100000)
    (he : ‖unitVec t₀ - vec (x,y)‖ ≤ 0.0000021) (ht : |θ-t₀| ≤ (b:ℝ)/S) :
    0 ≤ loCap x y b ∧ loCap x y b ≤ S ∧ (loCap x y b:ℝ)/S ≤ eroded (H θ) ∧
    0 ≤ hiPrice x y b ∧ price θ ≤ (hiPrice x y b:ℝ)/S := by
  obtain ⟨dpos,dl,du,ul,uu⟩ := bin_coordinates x y b θ t₀ hθ hb he ht
  have dpos' : 0 < x+(b+3) := by omega
  have cc := cos_pos_of_mem_Ioo (sector_mem hθ)
  have ss : 0 < (S:ℝ) := by norm_num [S]
  have lower := floor_ratio (max 0 (|y|-(b+3))) _ dpos'
  have upper := ceil_ratio (|y|+(b+3)) _ dpos
  have mid : |sin θ| * S / (cos θ * S) = |tan θ| := by
    rw [tan_eq_sin_div_cos,abs_div,abs_of_pos cc,mul_div_mul_right _ _ ss.ne']
  have lt := div_le_div₀ (by positivity) ul (mul_pos cc ss) du
  have ht' := div_le_div₀ ((show 0 ≤ |sin θ| * S by positivity).trans uu) uu
    (Int.cast_pos.mpr dpos : (0:ℝ) < ↑(x-(b+3))) dl
  rw [mid] at lt ht'
  have ln : (0:ℝ) ≤ ((max 0 (|y|-(b+3)):ℤ):ℝ) / ((x+(b+3):ℤ):ℝ) :=
    div_nonneg (Int.cast_nonneg.mpr (le_max_left _ _)) (Int.cast_pos.mpr dpos').le
  have t1 := pow_le_pow_left₀ ln lt 2
  have t2 := pow_le_pow_left₀ (abs_nonneg _) ht' 2
  rw [sq_abs] at t1 t2
  simp only [loCap,hiPrice,← abs_eq_max_neg]
  refine ⟨lower.1,min_le_left _ _,?_,le_min (by norm_num) upper.1,?_⟩
  · rw [eroded, tan_H _ hθ]
    apply le_max_of_le_right
    exact lower.2.trans (by linarith)
  · rw [Int.cast_min,le_div_iff₀ ss]
    apply le_min
    · apply (le_div_iff₀ ss).mp
      exact (min_le_left _ _).trans (by norm_num [S])
    · apply (le_div_iff₀ ss).mp
      exact (min_le_right _ _).trans ((div_le_div_of_nonneg_right t2
          (by norm_num : (0:ℝ) ≤ 2)).trans upper.2)

end Disk13.Fast
