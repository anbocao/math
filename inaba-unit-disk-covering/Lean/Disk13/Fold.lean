import Disk13.Fast

/-! Reduction by lattice shifts and reflections, and deterministic rounding of
fixed-point coordinates. All lengths except arguments of vec have their units
specified below. -/
namespace Disk13.Fast
open Real

theorem fold_bounds (x y : ℤ) :
    (0 ≤ (fold x y).1 ∧ (fold x y).1 ≤ 1000000) ∧
    (0 ≤ (fold x y).2 ∧ (fold x y).2 ≤ 866026) := by
  simp only [fold,S]
  omega

private theorem column (q : ℤ) :
    ∃ m : ℤ, |q+2*m*S| =
      ((min (q.natAbs % 2000000) (2000000 - q.natAbs % 2000000) : ℕ) : ℤ) := by
  unfold S
  let d : ℤ := ↑(q.natAbs / 2000000)
  by_cases h : q.natAbs % 2000000 ≤ 1000000
  · rcases le_total 0 q with a|a
    · refine ⟨-d,?_⟩
      unfold d; rw [←Int.natCast_natAbs]; omega
    · refine ⟨d,?_⟩
      unfold d; rw [←Int.natCast_natAbs]; omega
  · rcases le_total 0 q with a|a
    · refine ⟨-d-1,?_⟩
      unfold d; rw [←Int.natCast_natAbs]; omega
    · refine ⟨d+1,?_⟩
      unfold d; rw [←Int.natCast_natAbs]; omega

theorem rounded_bounds (x : ℤ) (hx : 0 ≤ x) (hx' : x ≤ 1000000) :
    0 ≤ rounded x ∧ rounded x ≤ 2000 := by
  unfold rounded
  omega

private theorem round_error (x : ℤ) : ((x:ℝ)-500*(rounded x:ℝ))^2 ≤ 250^2 := by
  have h : -250 ≤ x-500*rounded x ∧ x-500*rounded x ≤ 250 := by unfold rounded; omega
  have h' : -(250:ℝ) ≤ (x:ℝ)-500*(rounded x:ℝ) ∧ (x:ℝ)-500*(rounded x:ℝ) ≤ 250 := by
    exact_mod_cast h
  nlinarith [h'.1,h'.2]

theorem grid_near (x y : ℤ) :
    ‖vec (x,y) - vec (500*rounded x,500*rounded y)‖ ≤ 0.000354 := by
  have a : ‖vec (x,y) - vec (500*rounded x,500*rounded y)‖ ^ 2 ≤ 0.000354 ^ 2 := by
    norm_num [vec,S,Complex.sq_norm,Complex.normSq_apply]
    linarith only [round_error x,round_error y]
  nlinarith [a]

private theorem row_error (j : ℤ) (hj : |j| ≤ 29) :
    |(j:ℝ)*(1.732051-√3)| ≤ 0.000006 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have root : |1.732051-√3| ≤ (0.0000002:ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith [Real.sqrt_nonneg 3]
  have jj : |(j:ℝ)| ≤ 29 := by exact_mod_cast hj
  rw [abs_mul]
  exact (mul_le_mul jj root (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem shift_error (x y m j : ℤ) (hj : |j| ≤ 29) :
    ‖vec (x,y)+lat (m,-j) - vec (x-j*S+2*m*S,y-j*1732051)‖ ≤ 0.000006 := by
  have eq : vec (x,y)+lat (m,-j) - vec (x-j*S+2*m*S,y-j*1732051) =
      (((j:ℝ)*(1.732051-√3):ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> norm_num [vec,lat,lattice,S] <;> ring
  rw [eq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact row_error j hj

private theorem reflection (x y : ℤ) (v : ℂ) (B : ℝ) (h : ‖v-vec (x,y)‖ ≤ B) :
    ∃ u : ℂ, (u=v ∨ u= -v ∨ u=star v ∨ u= -star v) ∧ ‖u-vec (|x|,|y|)‖ ≤ B := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · exact ⟨v,Or.inl rfl,by rwa [abs_of_nonneg hx,abs_of_nonneg hy]⟩
  · refine ⟨star v,Or.inr (Or.inr (Or.inl rfl)),?_⟩
    have eq : vec (|x|,|y|) = star (vec (x,y)) := by
      rw [abs_of_nonneg hx,abs_of_nonpos hy]
      apply Complex.ext <;> norm_num [vec,Complex.star_def,neg_div]
    rwa [eq,← star_sub,norm_star]
  · refine ⟨-star v,Or.inr (Or.inr (Or.inr rfl)),?_⟩
    have eq : vec (|x|,|y|) = -star (vec (x,y)) := by
      rw [abs_of_nonpos hx,abs_of_nonneg hy]
      apply Complex.ext <;> norm_num [vec,Complex.star_def,neg_div]
    rwa [eq,neg_sub_neg,← star_sub,norm_star,norm_sub_rev]
  · refine ⟨-v,Or.inr (Or.inl rfl),?_⟩
    have eq : vec (|x|,|y|) = -vec (x,y) := by
      rw [abs_of_nonpos hx,abs_of_nonpos hy]
      apply Complex.ext <;> norm_num [vec,neg_div]
    rwa [eq,neg_sub_neg,norm_sub_rev]

/-- Every output of the integer table reduction is within six millionths
of a translated, possibly reflected copy of the input, in addition to any
pre-existing error D. -/
theorem fold_near (x y : ℤ) (hy : |y| ≤ 49000000) (v : ℂ) (D : ℝ)
    (hv : ‖v - vec (x,y)‖ ≤ D) :
    ∃ u : ℂ, (∃ k : Index, u=v+lat k ∨ u= -(v+lat k) ∨ u=star (v+lat k) ∨
      u= -star (v+lat k)) ∧ ‖u - vec (fold x y)‖ ≤ D+0.000006 := by
  let j := (y + 866025) / 1732051
  have hj : |j| ≤ 29 := by
    rw [abs_le] at hy ⊢
    unfold j; omega
  obtain ⟨m,hm⟩ := column (x-j*S)
  have g : ‖v+lat (m,-j) - vec (x-j*S+2*m*S,y-j*1732051)‖ ≤ D+0.000006 := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (vec (x,y)+lat (m,-j)) _).trans
    rw [add_sub_add_right_eq_sub]
    exact add_le_add hv (shift_error x y m j hj)
  obtain ⟨u,hu,dist⟩ := reflection _ _ _ _ g
  refine ⟨u,⟨(m,-j),hu⟩,?_⟩
  rw [hm,←Int.natCast_natAbs] at dist
  exact dist

end Disk13.Fast
