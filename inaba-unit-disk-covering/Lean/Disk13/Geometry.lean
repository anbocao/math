import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
The plane is ℂ with its usual Euclidean distance. No hypotheses on a verifier
are needed for the geometric graph estimate or the transcendental constants.
-/
noncomputable section
namespace Disk13
open Finset SimpleGraph Real
abbrev Idx := Fin 13
abbrev Cloud := Idx → ℂ

def band (r : ℝ) : Prop := 1.94 ≤ r ∧ r ≤ 2.06
def scalar (x y : ℂ) : ℝ := x.re * y.re + x.im * y.im
def cross (x y : ℂ) : ℝ := x.re * y.im - x.im * y.re
def good (x : ℂ) : Prop := 15/4 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ 17/4

theorem good_sub {x y : ℂ} (h : band (dist x y)) : good (x-y) := by
  rw [dist_eq_norm_sub] at h
  obtain ⟨h₁,h₂⟩ := h
  constructor <;> nlinarith [norm_nonneg (x-y)]

theorem scalar_bounds {x y : ℂ} (hx : good x) (hy : good y) (hxy : good (x-y)) :
    13/8 ≤ scalar x y ∧ scalar x y ≤ 19/8 := by
  have id : ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2*scalar x y := by
    simp only [Complex.sq_norm, Complex.normSq_apply, scalar, Complex.sub_re, Complex.sub_im]
    ring
  unfold good at *
  constructor <;> linarith

theorem cross_pos {x y z : ℂ} (hx : good x)
    (hxy : 13/8 ≤ scalar x y ∧ scalar x y ≤ 19/8)
    (hxz : 13/8 ≤ scalar x z ∧ scalar x z ≤ 19/8)
    (hyz : 13/8 ≤ scalar y z ∧ scalar y z ≤ 19/8) :
    0 < cross x y * cross x z := by
  have eq : cross x y * cross x z = ‖x‖^2 * scalar y z - scalar x y * scalar x z := by
    simp only [Complex.sq_norm, Complex.normSq_apply, scalar, cross]
    ring
  have h₁ := mul_le_mul hx.1 hyz.1 (by norm_num) (sq_nonneg ‖x‖)
  have h₂ := mul_le_mul hxy.2 hxz.2 (by linarith [hxz.1]) (by norm_num)
  linarith

theorem no_four (a b c d : ℂ) (hab : band (dist a b)) (hac : band (dist a c))
    (had : band (dist a d)) (hbc : band (dist b c)) (hbd : band (dist b d))
    (hcd : band (dist c d)) : False := by
  let x := a-b
  let y := a-c
  let z := a-d
  have hx : good x := good_sub hab
  have hy : good y := good_sub hac
  have hz : good z := good_sub had
  have hxy : good (x-y) := by
    rw [show x-y = c-b by dsimp [x,y]; ring]
    exact good_sub (by rwa [dist_comm])
  have hxz : good (x-z) := by
    rw [show x-z = d-b by dsimp [x,z]; ring]
    exact good_sub (by rwa [dist_comm])
  have hyz : good (y-z) := by
    rw [show y-z = d-c by dsimp [y,z]; ring]
    exact good_sub (by rwa [dist_comm])
  have p := scalar_bounds hx hy hxy
  have q := scalar_bounds hx hz hxz
  have r := scalar_bounds hy hz hyz
  have sc (u v : ℂ) : scalar u v = scalar v u := by unfold scalar; ring
  have cr (u v : ℂ) : cross u v = -cross v u := by unfold cross; ring
  have i := cross_pos hx p q r
  have j := cross_pos (y:=x) (z:=z) hy (by rwa [sc y x]) r q
  have k := cross_pos (y:=x) (z:=y) hz (by rwa [sc z x]) (by rwa [sc z y]) p
  rw [cr y x] at j
  rw [cr z x,cr z y] at k
  have h := mul_pos (mul_pos i j) k
  have h' := sq_nonneg (cross x y * cross x z * cross y z)
  linarith

def graph (p : Cloud) : SimpleGraph Idx where
  Adj i j := band (dist (p i) (p j))
  symm := by intro i j hij; rwa [dist_comm]
  loopless := by
    intro i
    norm_num [band]

theorem clique_free (p : Cloud) : (graph p).CliqueFree 4 := by
  intro t h
  rcases ((graph p).isNClique_iff.mp h) with ⟨cl,ct⟩
  rcases Finset.card_eq_four.mp ct with ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩
  exact no_four (p a) (p b) (p c) (p d)
    (cl (by simp) (by simp) ab) (cl (by simp) (by simp) ac)
    (cl (by simp) (by simp) ad) (cl (by simp) (by simp) bc)
    (cl (by simp) (by simp) bd) (cl (by simp) (by simp) cd)

theorem edge_bound (p : Cloud) [DecidableRel (graph p).Adj] :
    (graph p).edgeFinset.card ≤ 56 := by
  have h := SimpleGraph.CliqueFree.card_edgeFinset_le (r:=3) (clique_free p)
  rw [show Fintype.card Idx = 13 by simp [Idx]] at h
  exact h.trans (by decide)

def priceTotal : ℝ :=
  6*(1/5 - arctan (1/5)) + 12/50*(π/6 - arctan (1/5))

def threshold : ℝ := 13 * priceTotal - 13 * (2*√3 - π) + 2*√3

theorem threshold_lower : 0.49238 < threshold := by
  have x := Real.le_tan (Real.arctan_nonneg.mpr (show (0:ℝ) ≤ 239⁻¹ by norm_num))
    (Real.arctan_lt_pi_div_two _)
  rw [Real.tan_arctan] at x
  have h := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have rt : √3 ≤ (1.732050808 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  unfold threshold priceTotal
  rw [one_div]
  linarith only [x,h,rt,Real.pi_gt_d20]
end Disk13
