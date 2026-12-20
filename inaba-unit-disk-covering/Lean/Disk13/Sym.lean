import Disk13.Examples

/-! Sixfold symmetry of the rotation average, with reflection symmetry in
the angular variable.  The sum of the six sector integrals is periodic on
the triangular lattice. -/
noncomputable section
namespace Disk13
open Real MeasureTheory Finset

def fan (v : ℂ) : ℝ := ∑ k ∈ Finset.range 6, integralRow v (k * (π/3))

theorem row_add_angle (v : ℂ) (a b : ℝ) :
    integralRow (unitVec b*v) a = integralRow v (a+b) := by
  unfold integralRow
  simp_rw [kernel_shift]

theorem row_as_zero (v : ℂ) (a : ℝ) :
    integralRow v a = integralRow (unitVec a * v) 0 := by
  rw [row_add_angle,zero_add]

theorem radius_lat (v : ℂ) (j : Index) (t : ℝ) :
    radius (v + lat j) (0,t) = radius v (0,t) := by
  let f := fun k : Index => copyRadius (unitVec t) (v+lat k)
  have e : unitVec 0 = 1 := by simp [unitVec]
  have h := (Equiv.addLeft j).surjective.iInf_comp f
  simp only [Equiv.coe_addLeft,f,lat_add,← add_assoc] at h
  simp only [radius,e,one_mul]
  exact h

theorem row_lat (v : ℂ) (j : Index) :
    integralRow (v + lat j) 0 = integralRow v 0 := by
  unfold integralRow
  simp only [kernel,rayLoss,radius_lat]

theorem fan_lat (v : ℂ) (j : Index) : fan (v+lat j) = fan v := by
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨m,hm⟩ := lat_turn (π/3) (fun l => ⟨_,step_pos l⟩) k j
  rw [row_as_zero (v+lat j), row_as_zero v,mul_add,hm,row_lat]

theorem unit_conj (a : ℝ) : star (unitVec a) = unitVec (-a) := by
  simp only [unitVec,Complex.star_def,map_add,map_mul,Complex.conj_ofReal,
    Complex.conj_I,cos_neg,sin_neg,Complex.ofReal_neg]
  ring

theorem scalar_conj_pair (e w : ℂ) : scalar (star e) (star w) = scalar e w := by
  simp only [scalar,Complex.star_def,Complex.conj_re,Complex.conj_im,neg_mul_neg]

theorem copy_conj_pair (e w : ℂ) : copyRadius (star e) (star w) = copyRadius e w := by
  simp only [copyRadius,scalar_conj_pair]
  simp only [Complex.star_def,Complex.norm_conj]

def conjIndex (i : Index) : Index := (i.1+i.2,-i.2)
theorem conjIndex_surjective : Function.Surjective conjIndex := by
  rintro ⟨m,n⟩
  exact ⟨conjIndex (m,n),by simp [conjIndex]⟩

theorem lat_conj (i : Index) : lat (conjIndex i) = star (lat i) := by
  simp only [conjIndex,lat,lattice,Complex.star_def,map_add,map_mul,Complex.conj_ofReal,
    Complex.conj_I,map_intCast,map_ofNat]
  push_cast
  ring

theorem radius_conj (v : ℂ) (t : ℝ) :
    radius (star v) (0,t) = radius v (0,-t) := by
  let f := fun k : Index => copyRadius (unitVec t) (star v+lat k)
  have e : unitVec 0 = 1 := by simp [unitVec]
  have h := conjIndex_surjective.iInf_comp f
  have he : unitVec t = star (unitVec (-t)) := by rw [unit_conj,neg_neg]
  simp only [radius,e,one_mul]
  change (⨅ i, f i) = _
  rw [←h]
  apply iInf_congr
  intro i
  unfold f
  rw [lat_conj,←star_add,he,copy_conj_pair]
  rfl

theorem row_conj (v : ℂ) : integralRow (star v) 0 = integralRow v 0 := by
  have e (t : ℝ) : kernel (star v) (0,t) = kernel v (0,-t) := by
    simp only [kernel,rayLoss,radius_conj,H,cos_neg,price,tan_neg,neg_sq]
  have le : -(π/6) ≤ π/6 := by linarith [pi_pos]
  unfold integralRow sector
  simp_rw [e,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le le]
  rw [intervalIntegral.integral_comp_neg (fun t => kernel v (0,t)),neg_neg]

theorem fan_turn (v : ℂ) : fan (unitVec (π/3) * v) = fan v := by
  let f := fun i : ℕ => integralRow v ((i:ℝ)*(π/3))
  have he : f 6 = f 0 := by
    have t := (rows_periodic v) 0
    unfold f
    rw [show (6:ℕ)* (π/3) = 0 + 2*π by push_cast; ring]
    simpa using t
  have h := (Finset.sum_range_succ' f 6).symm.trans (Finset.sum_range_succ f 6)
  rw [he] at h
  have e := add_right_cancel h
  unfold f at e
  simp only [Nat.cast_succ,add_mul,one_mul] at e
  unfold fan
  simp_rw [row_add_angle]
  exact e

theorem fan_neg (v : ℂ) : fan (-v) = fan v := by
  have e : -v = unitVec (π/3)*(unitVec (π/3)*(unitVec (π/3)*v)) := by
    rw [←mul_assoc,←unit_add,←mul_assoc,←unit_add,show π/3+π/3+π/3=π by ring]
    simp [unitVec]
  rw [e,fan_turn,fan_turn,fan_turn]

theorem row_conj_angle (v : ℂ) (a : ℝ) : integralRow (star v) a = integralRow v (-a) := by
  have he : unitVec a * star v = star (unitVec (-a) * v) := by
    rw [star_mul,unit_conj,neg_neg,mul_comm]
  rw [row_as_zero (star v),row_as_zero v,he,row_conj]

theorem fan_conj (v : ℂ) : fan (star v) = fan v := by
  rw [←fan_turn (star v)]
  unfold fan
  rw [←Finset.sum_range_reflect (fun k : ℕ => integralRow v (k*(π/3))) 6]
  apply Finset.sum_congr rfl
  intro i hi
  have b := Finset.mem_range.mp hi
  have c : i ≤ 6-1 := by omega
  rw [row_add_angle,row_conj_angle,Nat.cast_sub c,
     show ((6-1 : ℕ) : ℝ) = 5 by norm_num]
  rw [show (5-(i:ℝ))*(π/3) = -(i*(π/3)+π/3) + 2*π by ring,
      (rows_periodic v) _]

theorem fan_angle (v : ℂ) (a : ℝ) :
    fan (unitVec a*v) = ∑ k ∈ Finset.range 6, integralRow v (k*(π/3)+a) := by
  unfold fan
  simp_rw [row_add_angle]

theorem row_all_int (v : ℂ) (a b : ℝ) : IntervalIntegrable (integralRow v) volume a b := by
  have hi : IntervalIntegrable (integralRow v) volume 0 (0+2*π) := by
    rw [zero_add]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr (rows_integrable v)
  exact (rows_periodic v).intervalIntegrable (by positivity) (by finiteness) hi a b

theorem row_shift_int (v : ℂ) (a b c : ℝ) :
    IntervalIntegrable (fun t => integralRow v (c+t)) volume a b := by
  have h := (row_all_int v (a+c) (b+c)).comp_add_left c
  simpa only [add_sub_cancel_right] using h

theorem fan_all_int (v : ℂ) (a b : ℝ) :
    IntervalIntegrable (fun t => fan (unitVec t * v)) volume a b := by
  have h := IntervalIntegrable.sum (Finset.range 6)
    (f:=fun k : ℕ => fun t => integralRow v (k*(π/3)+t))
    (fun i _ => row_shift_int v a b (i*(π/3)))
  simp_rw [fan_angle]
  simpa only [Finset.sum_apply] using h

theorem fan_int (r : ℝ) :
    IntervalIntegrable (fun a => fan (unitVec a * (r:ℂ))) volume 0 (π/6) :=
  fan_all_int _ _ _

theorem fan_rot_int (v : ℂ) :
    (∫ t in (0:ℝ)..π/3, fan (unitVec t*v)) = ∫ t in (0:ℝ)..2*π, integralRow v t := by
  let c := fun i : ℕ => (i:ℝ)*(π/3)
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (a:=c) (n:=6) (fun i _ => row_all_int v (c i) (c (i+1)))
  rw [show c 0 = 0 by simp [c],show c 6 = 2*π by unfold c; push_cast; ring] at h
  rw [← h]
  simp_rw [fan_angle]
  rw [intervalIntegral.integral_finset_sum
    (f:=fun i : ℕ => fun t => integralRow v (i*(π/3)+t))
    (fun i _ => row_shift_int _ _ _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_comp_add_left (integralRow v)]
  simp only [c,Nat.cast_succ,add_mul,one_mul,add_zero]

theorem fan_reflected (r t : ℝ) :
    fan (unitVec (π/3-t) * (r:ℂ)) = fan (unitVec t * (r:ℂ)) := by
  rw [sub_eq_add_neg,unit_add,mul_assoc,fan_turn]
  have h : unitVec (-t) * (r:ℂ) = star (unitVec t*(r:ℂ)) := by
    rw [star_mul,unit_conj,Complex.star_def,Complex.conj_ofReal,mul_comm]
  rw [h,fan_conj]

theorem fan_half_int (r : ℝ) :
    (∫ t in (0:ℝ)..π/3, fan (unitVec t * (r:ℂ))) =
      2 * ∫ t in (0:ℝ)..π/6, fan (unitVec t * (r:ℂ)) := by
  let f := fun t => fan (unitVec t * (r:ℂ))
  have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=π/6) f (π/3)
  rw [show π/3-π/6=π/6 by ring,sub_zero] at h
  unfold f at h
  simp_rw [fan_reflected] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (fan_int r) (fan_all_int _ _ _),←h,two_mul]

theorem fan_avg (r : ℝ) :
    avg (kernel (r:ℂ)) = 6/π * ∫ a in (0:ℝ)..π/6, fan (unitVec a * (r:ℂ)) := by
  rw [avg_as_rows,turnRange,←intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π),
    ←fan_rot_int,fan_half_int]
  ring

/-- Reverse any whole number of lattice turns. -/
theorem unrotate_index (k : ℕ) (j : Index) :
    ∃ i : Index, unitVec (-(k*(π/3))) * lat j = lat i := by
  rw [← mul_neg]
  exact lat_turn _ (fun i => ⟨_,step_neg i⟩) _ _

theorem scalar_unrotate (a : ℝ) (e w : ℂ) :
    scalar e (unitVec a * w) = scalar (unitVec (-a)*e) w := by
  rw [←unit_conj]
  simp only [scalar,Complex.mul_re,Complex.mul_im,Complex.star_def,
    Complex.conj_re,Complex.conj_im]
  ring

theorem copy_unrotate (a t : ℝ) (w : ℂ) :
    copyRadius (unitVec t) (unitVec a * w) = copyRadius (unitVec (t-a)) w := by
  have e : unitVec (-a)*unitVec t = unitVec (t-a) := by
    rw [←unit_add,add_comm,sub_eq_add_neg]
  simp only [copyRadius,scalar_unrotate,e,norm_mul,unit_norm,one_mul]

theorem radius_rot (w : ℂ) (k : ℕ) (t : ℝ) :
    radius w (k*(π/3),t) =
      ⨅ j : Index, copyRadius (unitVec (t-k*(π/3))) (w+lat j) := by
  let a := (k:ℝ)*(π/3)
  let f := fun j : Index => copyRadius (unitVec t) (unitVec a*w+lat j)
  let g := fun j : Index => copyRadius (unitVec (t-a)) (w+lat j)
  have e (j i : Index) (h : unitVec a * lat i = lat j) : f j = g i := by
    unfold f g
    rw [←h,←mul_add,copy_unrotate]
  have h : Set.range f = Set.range g := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      obtain ⟨i,hi⟩ := unrotate_index k j
      change unitVec (-a)*lat j = lat i at hi
      refine ⟨i,(e j i ?_).symm⟩
      rw [←hi,←mul_assoc,←unit_add,add_neg_cancel]
      simp [unitVec]
    · rintro ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := lat_turn (π/3) (fun l => ⟨_,step_pos l⟩) k i
      exact ⟨j,e j i hj⟩
  exact congrArg sInf h

/-- Change the ray direction instead of rotating the numerical cell. -/
theorem kernel_rot (w : ℂ) (k : ℕ) (t : ℝ) :
    kernel w (k*(π/3),t) =
      let ρ := ⨅ j : Index, copyRadius (unitVec (t-k*(π/3))) (w+lat j)
      let L := eroded (min ρ (H t))
      if 1 ≤ ρ then max (price t - L) ((price t - L)/12) else 0 := by
  simp only [kernel,rayLoss,radius_rot,eroded]

end Disk13
