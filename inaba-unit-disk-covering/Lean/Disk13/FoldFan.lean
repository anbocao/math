import Disk13.Pack
import Disk13.Fold
import Disk13.Sym

/-! The folded and rounded coordinates preserve the full six-sector
integral up to the specified uncertainty in the location. -/
namespace Disk13.Fast

theorem inside_fold (x y : ℤ) : inside (fold x y).1 (fold x y).2 = true := by
  have h := fold_bounds x y
  simpa only [inside,← abs_eq_max_neg,decide_eq_true_eq,abs_le] using
    (show (-1001000 ≤ (fold x y).1 ∧ (fold x y).1 ≤ 1001000) ∧
        (-868000 ≤ (fold x y).2 ∧ (fold x y).2 ≤ 868000) by omega)

theorem round_fold_bounds (x y : ℤ) :
    (0 ≤ rounded (fold x y).1 ∧ rounded (fold x y).1 ≤ 2000) ∧
    (0 ≤ rounded (fold x y).2 ∧ rounded (fold x y).2 ≤ 1732) := by
  have h := fold_bounds x y
  unfold rounded
  omega

theorem fan_fold (x y d : ℤ) (v : ℂ) (hy : |y| ≤ 49000000)
    (hv : ‖v-vec (x,y)‖ ≤ ((d:ℝ)+2)/S) :
    ∃ u, fan u = fan v ∧ close u (fold x y).1 (fold x y).2 (d+8) := by
  obtain ⟨u,⟨k,hk⟩,hu⟩ := fold_near x y hy v _ hv
  refine ⟨u,?_,?_⟩
  · rcases hk with rfl|rfl|rfl|rfl <;> simp only [fan_lat,fan_neg,fan_conj]
  · unfold close
    apply hu.trans
    norm_num [S]
    linarith

theorem fan_round (x y d : ℤ) (v : ℂ) (hv : close v x y d) :
    close v (500*rounded x) (500*rounded y) (d+354) := by
  unfold close at hv ⊢
  apply (norm_sub_le_norm_sub_add_norm_sub _ (vec (x,y)) _).trans
  apply (add_le_add hv (grid_near x y)).trans
  norm_num [S]
  linarith

end Disk13.Fast
