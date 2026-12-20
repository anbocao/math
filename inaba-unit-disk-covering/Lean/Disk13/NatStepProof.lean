import Disk13.Fast
namespace Disk13.Fast

private theorem signmul_eq (x y : ℤ) :
    ((signmul x y).1:ℤ) - (signmul x y).2 = x*y := by
  by_cases hx : x < 0 <;> by_cases hy : y < 0 <;>
    simp [signmul,hx,hy,abs_eq_max_neg] <;>
    rw [show max x (-x) = if x < 0 then -x else x by split <;> omega,
        show max y (-y) = if y < 0 then -y else y by split <;> omega] <;> simp [hx,hy]

private theorem nat_final (den num m : ℕ) :
    (if num*1000000 ≥ m*den then (m:ℤ) else
        let z := num*1000000 / den
        ↑(min m (z+z*z/(2*1000000)))) =
    (if (num:ℤ)*S ≥ m*den then (m:ℤ) else
        let z := (num:ℤ)*S / den
        min (m:ℤ) (z+z*z/(2*S))) := by
  have eq : num*1000000 ≥ m*den ↔ (num:ℤ)*S ≥ m*den := by unfold S; norm_cast
  simp only [eq, Nat.cast_min, Int.natCast_add, Int.natCast_mul, Int.natCast_div]
  rfl

private theorem nat_tail (p q err n m d : ℕ) :
    (let den := 2*(p+err+1000000*d-q)
     if den = 0 then (m:ℤ) else
       let num := n-(den+d*d)
       if num = 0 then 0 else
         if num*1000000 ≥ m*den then ↑m else
           let z := num*1000000 / den
           ↑(min m (z+z*z/(2*1000000)))) =
    (let den := 2*((p:ℤ)-q+err+S*d)
     if den ≤ 0 then (m:ℤ) else
       let num := (n:ℤ)-den-d*d
       if num ≤ 0 then 0 else
         if num*S ≥ m*den then ↑m else
           let z := num*S / den
           min (m:ℤ) (z+z*z/(2*S))) := by
  let den := 2*(p+err+1000000*d-q)
  let num := n-(den+d*d)
  have hd : den = 0 ↔ 2*((p:ℤ)-q+err+S*d) ≤ 0 := by unfold den S; omega
  by_cases h : den = 0
  · exact (if_pos h).trans (if_pos (hd.mp h)).symm
  have he : (den:ℤ) = 2*((p:ℤ)-q+err+S*d) := by unfold den S; omega
  dsimp only
  rw [← he,if_neg h,if_neg (show ¬ (den:ℤ) ≤ 0 by omega)]
  have hn : num = 0 ↔ (n:ℤ)-den-d*d ≤ 0 := by unfold num; omega
  by_cases k : num = 0
  · exact (if_pos k).trans (if_pos (hn.mp k)).symm
  have he' : (num:ℤ) = (n:ℤ)-den-d*d := by unfold num at *; omega
  rw [← he',if_neg k,if_neg (show ¬ (num:ℤ) ≤ 0 by omega)]
  exact nat_final den num m

theorem stepN_eq (w : Copy) (ex ey b d m : ℤ) :
    stepN w ex ey b d m = step w ex ey b d m := by
  unfold stepN
  split
  · rfl
  rename_i h
  have wn := Int.toNat_of_nonneg (show 0 ≤ w.n by omega)
  have hb := Int.toNat_of_nonneg (show 0 ≤ b by omega)
  have hd := Int.toNat_of_nonneg (show 0 ≤ d by omega)
  have hm := Int.toNat_of_nonneg (show 0 ≤ m by omega)
  let X := signmul w.x ex
  let Y := signmul w.y ey
  let U := signmul w.x ey
  let V := signmul w.y ex
  let p := X.1 + Y.1
  let q := X.2 + Y.2
  let cp := U.1 + V.2
  let cn := U.2 + V.1
  let cross := (cp-cn)+(cn-cp)
  let err := 8*1000000 + 2*b.toNat*b.toNat + (cross*b.toNat + (1000000-1))/1000000
  have dot : (p:ℤ)-q = w.x*ex+w.y*ey := by
    have a := signmul_eq w.x ex
    have c := signmul_eq w.y ey
    unfold p q X Y
    omega
  have crossed : cross = (w.x*ey-w.y*ex).natAbs := by
    have a := signmul_eq w.x ey
    have c := signmul_eq w.y ex
    unfold cross cp cn U V
    omega
  have err' : (err:ℤ) = 8*S+2*b*b+((w.x*ey-w.y*ex).natAbs*b+S-1)/S := by
    unfold err
    rw [crossed]
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_div,hb,add_sub_assoc]
    rfl
  have hit : w.n.toNat + 2*(q + err + 1000000*d.toNat) < 2*p ↔
      w.n - 2*((w.x*ex+w.y*ey)-(8*S+2*b*b+((w.x*ey-w.y*ex).natAbs*b+S-1)/S)) < -2*S*d := by
    rw [←err',←dot]
    unfold S
    omega
  have tail := nat_tail p q err w.n.toNat m.toNat d.toNat
  conv_rhs at tail => rw [wn,hm,hd,err',dot]
  by_cases yes : w.n.toNat + 2*(q + err + 1000000*d.toNat) < 2*p
  · exact (if_pos yes).trans (if_pos (hit.mp yes)).symm
  · exact (if_neg yes).trans (tail.trans (if_neg (mt hit.mpr yes)).symm)
end Disk13.Fast
