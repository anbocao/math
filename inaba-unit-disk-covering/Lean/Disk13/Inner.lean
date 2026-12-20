import Disk13.Fast
/-! Correctness of a single update of the lower bound on radial loss. -/
namespace Disk13.Fast
open Real

theorem inner_dot_le (e w : ℂ) (he : ‖e‖ = 1) :
    |scalar e w| ≤ ‖w‖ := by
  have h := norm_difference w e he (scalar e w)
  nlinarith [sq_nonneg ‖w - (scalar e w : ℂ)*e‖,sq_abs (scalar e w),norm_nonneg w]

theorem inner_back (e w q : ℂ) (he : ‖e‖ = 1) (B d m : ℝ)
    (perturb : ‖q-w‖ ≤ d) (hi : scalar e w ≤ B)
    (den : B + d ≤ 0) (hm : m ≤ 1) :
    m ≤ max 0 ((copyRadius e q ^ 2 - 1)/2) := by
  have h := (le_abs_self _).trans ((inner_dot_le e (q-w) he).trans perturb)
  rw [show scalar e (q-w) = scalar e q - scalar e w by
    simp only [scalar,Complex.sub_re,Complex.sub_im]; ring] at h
  rw [copyRadius,if_neg (by linarith : ¬ 0 < scalar e q)]
  exact le_max_of_le_right (by linarith)

theorem inner_front (e w q : ℂ) (he : ‖e‖ = 1) (B d z m : ℝ)
    (perturb : ‖q-w‖ ≤ d) (hi : scalar e w ≤ B) (den : 0 < B + d)
    (hz : 0 ≤ z) (zok : z*(2*(B+d)) ≤ ‖w‖^2-2*B-2*d-d^2)
    (hm : m ≤ 1) (hmz : m ≤ z+z^2/2) :
    m ≤ max 0 ((copyRadius e q ^ 2 - 1)/2) := by
  have ex (t : ℝ) := extension e w q he d B z t perturb hi den ((le_div_iff₀ (by positivity)).mpr zok)
  apply le_max_of_le_right
  rcases le_total z 1 with h|h
  · have g := threshold_copy e q he (1+z) (by linarith) (by linarith) (ex (1+z) (by linarith) le_rfl)
    nlinarith
  · have g := threshold_copy e q he 2 (by norm_num) le_rfl (ex 2 (by norm_num) (by linarith))
    nlinarith

theorem inner_cauchy (z w : ℂ) : |scalar z w| ≤ ‖z‖ * ‖w‖ := by
  have e : (‖z‖*‖w‖)^2 = (scalar z w)^2 + (cross z w)^2 := by
    simp only [mul_pow,Complex.sq_norm,Complex.normSq_apply,scalar,cross]
    ring
  nlinarith [sq_nonneg (cross z w),sq_abs (scalar z w),mul_nonneg (norm_nonneg z) (norm_nonneg w)]

theorem inner_mid (x y w : ℂ) (approx : ‖x-y‖ ≤ 0.0000021) (len : ‖w‖ ≤ 2.32) :
    |scalar x w - scalar y w| ≤ 0.000005 := by
  rw [show scalar x w - scalar y w = scalar (x-y) w by
    simp only [scalar,Complex.sub_re,Complex.sub_im]; ring]
  exact (inner_cauchy _ _).trans ((mul_le_mul approx len (norm_nonneg _) (by norm_num)).trans
    (by norm_num))

theorem inner_dot_error (w u : ℂ) (t t₀ s : ℝ)
    (len : ‖w‖ ≤ 2.32) (approx : ‖unitVec t₀-u‖ ≤ 0.0000021)
    (hs : |t-t₀| ≤ s) (small : s ≤ 0.1) :
    |scalar (unitVec t) w - scalar u w| ≤ 0.000008 + 2*s^2 + s*|scalar (Complex.I*u) w| := by
  let D := scalar (unitVec t₀) w
  let C := scalar (Complex.I*unitVec t₀) w
  let C₀ := scalar (Complex.I*u) w
  have rot : scalar (unitVec t) w = cos (t-t₀)*D + sin (t-t₀)*C := by
    unfold D C
    rw [show unitVec t = unitVec (t-t₀)*unitVec t₀ by rw [← unit_add,sub_add_cancel]]
    simp only [scalar,unitVec,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
       Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  have hd : |D| ≤ 2.32 := (inner_dot_le _ _ (unit_norm _)).trans len
  have ed : |D-scalar u w| ≤ 0.000005 := inner_mid _ _ _ approx len
  have ec : |C-C₀| ≤ 0.000005 := by
    apply inner_mid _ _ _ _ len
    rwa [← mul_sub,norm_mul,Complex.norm_I,one_mul]
  have ps := (abs_nonneg _).trans hs
  have a : |cos (t-t₀) - 1| ≤ s^2/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
    nlinarith [one_sub_sq_div_two_le_cos (x:=t-t₀),sq_abs (t-t₀),abs_nonneg (t-t₀)]
  have b := mul_le_mul a hd (abs_nonneg _) (by positivity)
  rw [←abs_mul] at b
  have c : |C| ≤ |C₀| + 0.000005 := by linarith [abs_sub_abs_le_abs_sub C C₀]
  have d := mul_le_mul (Real.abs_sin_le_abs.trans hs) c (abs_nonneg _) ps
  rw [←abs_mul] at d
  have e : cos (t-t₀)*D + sin (t-t₀)*C - scalar u w =
      (cos (t-t₀)-1)*D + sin (t-t₀)*C + (D-scalar u w) := by ring
  rw [rot,e]
  refine (abs_add_le _ _).trans ?_
  change _ ≤ 0.000008 + 2*s^2 + s*|C₀|
  linarith only [ed,abs_add_le ((cos (t-t₀)-1)*D) (sin (t-t₀)*C),b,d,small,sq_nonneg s]

theorem inner_vec_re (x y : ℤ) : (vec (x,y)).re = (x:ℝ)/S := by
  simp only [vec,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem inner_vec_im (x y : ℤ) : (vec (x,y)).im = (y:ℝ)/S := by
  simp only [vec,Complex.add_im,Complex.ofReal_re,Complex.mul_im,
    Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem inner_vec_norm (w : Copy) (wn : w.n = w.x*w.x+w.y*w.y) :
    ‖vec (w.x,w.y)‖^2 = (w.n:ℝ)/S^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,inner_vec_re,inner_vec_im,wn]
  push_cast
  ring

theorem inner_err_round (a b : ℤ) :
    0.000008 + 2*((b:ℝ)/S)^2 + ((b:ℝ)/S)*|(a:ℝ)/S^2| ≤
      ((8*S+2*b*b+((a.natAbs:ℤ)*b+S-1)/S : ℤ):ℝ) / S^2 := by
  let v := (a.natAbs:ℤ)*b+S-1
  have e := Int.mul_ediv_add_emod v S
  have h := Int.emod_lt_of_pos v (by norm_num [S] : 0 < S)
  have q : (a.natAbs:ℤ)*b ≤ S*(v/S) := by unfold v at *; omega
  have cast := (Int.cast_le (R:=ℝ)).mpr q
  rw [Int.cast_mul,Int.cast_mul,Int.natCast_natAbs,Int.cast_abs] at cast
  change _ ≤ ((8*S+2*b*b+v/S:ℤ):ℝ) / S^2
  rw [abs_div,abs_of_nonneg (sq_nonneg (S:ℝ))]
  push_cast
  norm_num [S] at cast ⊢
  linarith

theorem inner_dot (w : Copy) (ex ey b : ℤ) (t t₀ : ℝ)
    (len : ‖vec (w.x,w.y)‖ ≤ 2.32) (hb : b ≤ 100000)
    (he : ‖unitVec t₀-vec (ex,ey)‖ ≤ 0.0000021) (ht : |t-t₀| ≤ (b:ℝ)/S) :
    let dot := w.x*ex + w.y*ey
    let c := w.x*ey-w.y*ex
    let err := 8*S+2*b*b+(c.natAbs*b+S-1)/S
    ((dot-err:ℤ):ℝ)/S^2 ≤ scalar (unitVec t) (vec (w.x,w.y)) ∧
    scalar (unitVec t) (vec (w.x,w.y)) ≤ ((dot+err:ℤ):ℝ)/S^2 := by
  intro dot c err
  have d : scalar (vec (ex,ey)) (vec (w.x,w.y)) = (dot:ℝ)/S^2 := by
    unfold scalar dot
    rw [inner_vec_re,inner_vec_re,inner_vec_im,inner_vec_im]
    push_cast
    ring
  have p : scalar (Complex.I*vec (ex,ey)) (vec (w.x,w.y)) = -((c:ℝ)/S^2) := by
    unfold scalar c
    simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,inner_vec_re,inner_vec_im]
    push_cast
    ring
  have small : (b:ℝ)/S ≤ 0.1 := by
    have h : (b:ℝ) ≤ 100000 := by exact_mod_cast hb
    norm_num [S]
    linarith
  have h := inner_dot_error _ _ _ _ _ len he ht small
  rw [d,p,abs_neg] at h
  have z := abs_le.mp (h.trans (inner_err_round c b))
  change -((err:ℝ)/S^2) ≤ _ ∧ _ ≤ (err:ℝ)/S^2 at z
  rw [Int.cast_sub dot err,Int.cast_add dot err,sub_div,add_div (dot:ℝ) (err:ℝ)]
  constructor <;> linarith

private theorem inner_update (n den m : ℤ) (hn : 0 < n) (hd : 0 < den) (hm : 0 ≤ m) :
    let v := if n*S ≥ m*den then m else
        let z := n*S/den
        min m (z+z*z/(2*S))
    0 ≤ v ∧ v ≤ m ∧
      ∃ z : ℤ, 0 ≤ z ∧ z*den ≤ n*S ∧
      (v:ℝ)/S ≤ (z:ℝ)/S + ((z:ℝ)/S)^2/2 := by
  dsimp only
  split
  · rename_i hcut
    exact ⟨hm,le_rfl,m,hm,hcut,by nlinarith [sq_nonneg ((m:ℝ)/S)]⟩
  · let z := n*S/den
    have hz : 0 ≤ z := Int.ediv_nonneg (mul_nonneg hn.le (by norm_num [S])) hd.le
    have hz2 : 0 ≤ z*z/(2*S) :=
      Int.ediv_nonneg (mul_nonneg hz hz) (by norm_num [S])
    refine ⟨le_min hm (add_nonneg hz hz2),min_le_left _ _,z,hz,Int.ediv_mul_le _ hd.ne',?_⟩
    have b := (Int.cast_le (R:=ℝ)).mpr (Int.ediv_mul_le (z*z) (by norm_num [S] : 2*S ≠ 0))
    have g := (Int.cast_le (R:=ℝ)).mpr (min_le_right m (z+z*z/(2*S)))
    apply le_trans (div_le_div_of_nonneg_right g (by norm_num [S] : (0:ℝ) ≤ S))
    rw [Int.cast_add]
    rw [Int.cast_mul,Int.cast_mul z z] at b
    norm_num [S] at b ⊢
    linarith

private theorem inner_done (w : Copy) (e q : ℂ) (he : ‖e‖ = 1)
    (wn : w.n = w.x*w.x+w.y*w.y) (B d z m : ℤ)
    (perturb : ‖q-vec (w.x,w.y)‖ ≤ (d:ℝ)/S)
    (hi : scalar e (vec (w.x,w.y)) ≤ (B:ℝ)/S^2)
    (den : 0 < 2*(B+S*d)) (hz : 0 ≤ z)
    (hzden : z*(2*(B+S*d)) ≤ (w.n-2*(B+S*d)-d*d)*S)
    (hm : m ≤ S) (hmz : (m:ℝ)/S ≤ (z:ℝ)/S + ((z:ℝ)/S)^2/2) :
    (m:ℝ)/S ≤ eroded (copyRadius e q) := by
  have h1 := (Int.cast_lt (R:=ℝ)).mpr den
  have h2 := (Int.cast_le (R:=ℝ)).mpr hzden
  have h3 := (Int.cast_le (R:=ℝ)).mpr hm
  have h4 := (Int.cast_le (R:=ℝ)).mpr hz
  apply inner_front e _ q he _ _ ((z:ℝ)/S) _ perturb hi _ _ _ _ hmz
  · norm_num [S] at h1 ⊢; linarith
  · rw [Int.cast_zero] at h4; exact div_nonneg h4 (by norm_num [S])
  · rw [inner_vec_norm _ wn]; norm_num [S] at h2 ⊢; linarith
  · norm_num [S] at h3 ⊢; linarith

theorem step_sound (w : Copy) (ex ey b d m : ℤ) (t t₀ : ℝ) (q : ℂ)
    (wn : w.n = w.x*w.x + w.y*w.y) (len : ‖vec (w.x,w.y)‖ ≤ 2.32)
    (hm : 0 ≤ m ∧ m ≤ S) (hd : 0 ≤ d ∧ d ≤ 5000) (hb : 0 ≤ b ∧ b ≤ 100000)
    (hw : ‖q-vec (w.x,w.y)‖ ≤ (d:ℝ)/S) (he : ‖unitVec t₀-vec (ex,ey)‖ ≤ 0.0000021)
    (ht : |t-t₀| ≤ (b:ℝ)/S) :
    let z := step w ex ey b d m
    z ≤ m ∧ (z < 0 → ‖q-unitVec t‖ < 1) ∧
      (0 ≤ z → (z:ℝ)/S ≤ eroded (copyRadius (unitVec t) q)) := by
  let dot := w.x*ex + w.y*ey
  let c := w.x*ey-w.y*ex
  let err := 8*S+2*b*b+(c.natAbs*b+S-1)/S
  let B := dot+err
  let den := 2*(B+S*d)
  let num := w.n-den-d*d
  obtain ⟨lo,hi⟩ := inner_dot w ex ey b t t₀ len hb.2 he ht
  change ((dot-err:ℤ):ℝ)/S^2 ≤ scalar (unitVec t) (vec (w.x,w.y)) at lo
  change scalar (unitVec t) (vec (w.x,w.y)) ≤ (B:ℝ)/S^2 at hi
  by_cases hit : w.n-2*(dot-err) < -2*S*d
  · have val : step w ex ey b d m = -1 := if_pos hit
    simp only [val]
    refine ⟨by omega,fun _ => ?_,by intro h; omega⟩
    refine exclude _ _ q (unit_norm t) _ _ ?_ hw lo ?_
    · have a := (Int.cast_le (R:=ℝ)).mpr hd.2
      norm_num [S] at a ⊢; linarith
    · have a := (Int.cast_lt (R:=ℝ)).mpr hit
      rw [inner_vec_norm _ wn]
      generalize (dot-err:ℤ) = j at a ⊢
      norm_num [S] at a ⊢; linarith
  have val : step w ex ey b d m = if den ≤ 0 then m else if num ≤ 0 then 0 else
      if num*S ≥ m*den then m else
        let z := num*S / den
        min m (z+z*z/(2*S)) := if_neg hit
  simp only [val]
  split
  · rename_i h
    refine ⟨le_rfl,fun x => False.elim (by omega),fun _ => ?_⟩
    apply inner_back _ _ q (unit_norm t) _ _ _ hw hi
    · have a := (Int.cast_le (R:=ℝ)).mpr h
      unfold den at a
      norm_num [S] at a ⊢; linarith
    · have a := (Int.cast_le (R:=ℝ)).mpr hm.2
      norm_num [S] at a ⊢; linarith
  · rename_i hden
    split
    · exact ⟨hm.1,fun x => False.elim (by omega),fun _ => by simp [eroded]⟩
    · rename_i hnum
      obtain ⟨nn,small,z,hz,hzden,hmz⟩ :=
        inner_update num den m (lt_of_not_ge hnum) (lt_of_not_ge hden) hm.1
      exact ⟨small,fun x => False.elim ((not_lt.mpr nn) x),fun _ =>
        inner_done w _ q (unit_norm t) wn B d z _ hw hi (lt_of_not_ge hden)
          hz hzden (small.trans hm.2) hmz⟩
end Disk13.Fast
