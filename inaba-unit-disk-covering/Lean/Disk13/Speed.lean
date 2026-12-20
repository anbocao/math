import Disk13.Fast
namespace Disk13.Fast

theorem muldiv_eq (r v : ℤ) : muldiv r v = r*v/10000000000 := by
  unfold muldiv
  split
  · rfl
  · rename_i h
    have hr : 0 ≤ r := by omega
    have hv : 0 ≤ v := by omega
    rw [Int.natCast_ediv,Int.natCast_mul,Int.toNat_of_nonneg hr,Int.toNat_of_nonneg hv]
    rfl

theorem quick_eq (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : x ≤ 1000000) (hY : y ≤ 866026) :
    quick x y =
    if 5*y ≤ 3*x then (x,y) else
      let a := (1000000*x+1732051*y)/2000000
      let b := (1732051*x-1000000*y)/2000000
      (min a (2000000-a),max b (-b)) := by
  unfold quick
  dsimp only
  split
  · rw [if_pos (by omega : 5*y ≤ 3*x)]
  · rw [if_neg (by omega : ¬5*y ≤ 3*x)]
    apply Prod.ext
    · dsimp only
      omega
    · dsimp only
      split
      · rename_i h
        have k : 0 ≤ (1732051*x-1000000*y)/2000000 := by omega
        rw [max_eq_left (neg_le_self k), Int.natCast_ediv, Int.natCast_sub h,
          Int.natCast_mul,Int.natCast_mul,Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy]
        rfl
      · omega

end Disk13.Fast
