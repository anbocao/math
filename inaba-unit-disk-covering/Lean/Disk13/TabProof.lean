import Disk13.Speed
import Disk13.FoldFan
import Disk13.RayProof
import Disk13.GridBound
import Disk13.ParProof
import Disk13.Shrink

/-! A triangular array suffices after folding and reflecting. The error
budget pays for both reductions and the final nearest-grid rounding. -/
namespace Disk13.Fast

private theorem lookup_eval (n m : ℕ) (e i j : ℤ)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hu : i.toNat < 2001) (hb : 5*j.toNat ≤ 3*i.toNat + 4) :
    ((table n m e)[i.toNat]!)[j.toNat]! =
      evalFan (rays n) (rays (n*m)) n m e (500*i) (500*j) := by
  have hj' : j.toNat < (3*i.toNat+4)/5+1 := by omega
  simp only [table, pmemo_spec _ _ _ hu, memo_spec _ _ _ hj',Int.toNat_of_nonneg hi,
      Int.toNat_of_nonneg hj]

theorem look_bound (n m : ℕ) (d e : ℤ) (hn : 6 ≤ n) (hm : 0 < m)
    (hd : 0 ≤ d) (hde : d+364 ≤ e) (he : e ≤ 2000)
    (x y : ℤ) (v : ℂ) (hv : close v (fold x y).1 (fold x y).2 (d+8)) :
    fan v ≤ (look (table n m e) (fold x y):ℝ)/100000000 := by
  obtain ⟨hx,hy⟩ := fold_bounds x y
  let w := shrink (fold x y).1 (fold x y).2
  have qw : quick (fold x y).1 (fold x y).2 = w := quick_eq _ _ hx.1 hy.1 hx.2 hy.2
  obtain ⟨hi,hj,hu,hv',hb⟩ := shrink_indices _ _ hx hy
  have ib : inside (500*rounded w.1) (500*rounded w.2) = true := by
    simp only [inside,← abs_eq_max_neg,decide_eq_true_eq,abs_le,w]
    omega
  obtain ⟨u,eq,h⟩ := fan_shrink _ _ _ _ hx hy hv
  have near : close u (500*rounded w.1) (500*rounded w.2) e := by
    apply (fan_round _ _ _ _ h).trans
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show d+8+2+354 ≤ e by omega))
      (by norm_num [S])
  simp only [look,qw,w,lookup_eval n m e _ _ hi hj hu hb,←eq]
  exact grid_bound u _ _ _ n m hn hm (ray_bound u _ _ e ib ⟨by omega,he⟩ near)

end Disk13.Fast
