import Disk13.Pack
import Disk13.Fold
import Disk13.Sym

/-! A further reflection in the line of angle π/6, followed by folding
at x = 1. This reduces the table to a triangular set of indices. -/
namespace Disk13.Fast
open Real

@[inline] def shrink (x y : ℤ) : V :=
  if 5*y ≤ 3*x then (x,y) else
    let a := (1000000*x+1732051*y)/2000000
    let b := (1732051*x-1000000*y)/2000000
    (min a (2000000-a),max b (-b))

theorem shrink_bounds (x y : ℤ) (hx : 0 ≤ x ∧ x ≤ 1000000) (hy : 0 ≤ y ∧ y ≤ 866026) :
    (0 ≤ (shrink x y).1 ∧ (shrink x y).1 ≤ 1000000) ∧
    (0 ≤ (shrink x y).2 ∧ 5*(shrink x y).2 ≤ 3*(shrink x y).1+10) := by
  unfold shrink
  split <;> dsimp only <;> omega

theorem shrink_indices (x y : ℤ) (hx : 0 ≤ x ∧ x ≤ 1000000) (hy : 0 ≤ y ∧ y ≤ 866026) :
    let i := rounded (shrink x y).1
    let j := rounded (shrink x y).2
    0 ≤ i ∧ 0 ≤ j ∧ i.toNat < 2001 ∧ j.toNat < 1201 ∧ 5*j.toNat ≤ 3*i.toNat + 4 := by
  have h := shrink_bounds x y hx hy
  unfold rounded
  dsimp only
  omega

private theorem rotate_coord (x y : ℤ) (hy : 0 ≤ y ∧ y ≤ 1000000) :
    |((x:ℝ)+√3*y)/2000000 - (((1000000*x+1732051*y)/2000000:ℤ):ℝ)/1000000| ≤ 0.0000012 := by
  let a := (1000000*x+1732051*y)/2000000
  have e : 0 ≤ 1000000*x+1732051*y-2000000*a ∧
      1000000*x+1732051*y-2000000*a ≤ 2000000 := by unfold a; omega
  have h : 0 ≤ 1000000*(x:ℝ)+1732051*y-2000000*a ∧
      1000000*(x:ℝ)+1732051*y-2000000*a ≤ 2000000 := by exact_mod_cast e
  have root : |√3-1.732051| ≤ (0.0000002:ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have gy : |(y:ℝ)| ≤ 1000000 := by
    exact_mod_cast (show |y| ≤ 1000000 by rw [abs_of_nonneg hy.1]; exact hy.2)
  have b := mul_le_mul root gy (abs_nonneg _) (by norm_num)
  rw [←abs_mul,abs_le] at b
  change |((x:ℝ)+√3*y)/2000000 - (a:ℝ)/1000000| ≤ _
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,b.1,b.2]

private theorem rotate_approx (x y : ℤ) (hx : 0 ≤ x ∧ x ≤ 1000000)
    (hy : 0 ≤ y ∧ y ≤ 866026) :
    let a := (1000000*x+1732051*y)/2000000
    let b := (1732051*x-1000000*y)/2000000
    ‖unitVec (π/3)*star (vec (x,y)) - vec (a,b)‖ ≤ 0.000002 := by
  intro a b
  let z := unitVec (π/3)*star (vec (x,y)) - vec (a,b)
  have re : z.re = ((x:ℝ)+√3*y)/2000000 - (a:ℝ)/1000000 := by
    norm_num [z,vec,S,Complex.star_def,unitVec,cos_pi_div_three,sin_pi_div_three]
    ring
  have im : z.im = (((-y:ℤ):ℝ)+√3*x)/2000000 - (b:ℝ)/1000000 := by
    norm_num [z,vec,S,Complex.star_def,unitVec,cos_pi_div_three,sin_pi_div_three]
    ring
  have hr : |z.re| ≤ 0.0000012 := by
    rw [re]
    exact rotate_coord x y ⟨hy.1,by omega⟩
  have hi : |z.im| ≤ 0.0000012 := by
    rw [im,show b = (1000000*(-y)+1732051*x)/2000000 by unfold b; ring_nf]
    exact rotate_coord (-y) x hx
  apply (sq_le_sq₀ (norm_nonneg z) (by norm_num : (0:ℝ) ≤ 0.000002)).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  have r := pow_le_pow_left₀ (abs_nonneg _) hr 2
  have i := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at r i
  linarith only [r,i]

private theorem edge_reflect (x y d : ℤ) (v : ℂ) (hv : close v x y d) :
    ∃ u, fan u = fan v ∧ close u (min x (2000000-x)) (max y (-y)) d := by
  obtain ⟨w,hw,hw'⟩ : ∃ w, fan w = fan v ∧ close w x (max y (-y)) d := by
    rcases le_total (-y) y with h|h
    · exact ⟨v,rfl,by rwa [max_eq_left h]⟩
    refine ⟨star v,fan_conj _,?_⟩
    have e : vec (x,-y) = star (vec (x,y)) := by
      apply Complex.ext <;> norm_num [vec,Complex.star_def,neg_div]
    unfold close
    rw [max_eq_right h,e,←star_sub,norm_star]
    exact hv
  rcases le_total x (2000000-x) with h|h
  · exact ⟨w,hw,by rwa [min_eq_left h]⟩
  refine ⟨-star w + lat (1,0),by rw [fan_lat,fan_neg,fan_conj,hw],?_⟩
  have e (z : ℤ) : vec (2000000-x,z) = -star (vec (x,z)) + lat (1,0) := by
    apply Complex.ext <;> norm_num [vec,S,lat,lattice,Complex.star_def]
    ring
  unfold close
  rw [min_eq_right h,e,add_sub_add_right_eq_sub,neg_sub_neg,←star_sub,norm_star,norm_sub_rev]
  exact hw'

/-- Every point consistent with the original integer coordinates has an
equivalent point within the uncertainty at the reduced coordinates. -/
theorem fan_shrink (x y d : ℤ) (v : ℂ) (hx : 0 ≤ x ∧ x ≤ 1000000)
    (hy : 0 ≤ y ∧ y ≤ 866026) (hv : close v x y d) :
    ∃ u, fan u = fan v ∧ close u (shrink x y).1 (shrink x y).2 (d+2) := by
  unfold shrink
  split
  · refine ⟨v,rfl,?_⟩
    unfold close at hv ⊢
    dsimp only
    apply hv.trans
    norm_num [S]
    linarith
  let a := (1000000*x+1732051*y)/2000000
  let b := (1732051*x-1000000*y)/2000000
  let w := unitVec (π/3)*star v
  have hw : close w a b (d+2) := by
    unfold close at hv ⊢
    apply (norm_sub_le_norm_sub_add_norm_sub _ (unitVec (π/3)*star (vec (x,y))) _).trans
    unfold w
    rw [←mul_sub,norm_mul,unit_norm,one_mul,←star_sub,norm_star]
    apply (add_le_add hv (rotate_approx x y hx hy)).trans
    norm_num [S]
    linarith
  obtain ⟨u,hu,h⟩ := edge_reflect _ _ _ _ hw
  exact ⟨u,hu.trans ((fan_turn _).trans (fan_conj _)),h⟩

end Disk13.Fast
