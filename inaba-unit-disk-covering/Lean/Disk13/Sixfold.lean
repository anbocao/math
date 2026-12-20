import Disk13.Discrete
noncomputable section
namespace Disk13
open MeasureTheory Real
def turn (k : Fin 6) : ℝ := (k.val:ℝ)*(π/3)

theorem step_pos (k : Index) : unitVec (π/3) * lat k = lat (-k.2,k.1+k.2) := by
  rw [unitVec,cos_pi_div_three,sin_pi_div_three]
  apply Complex.ext <;> norm_num [lat,lattice] <;>
    linarith only [congrArg (fun x : ℝ => (k.2:ℝ)*x) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]

theorem step_neg (k : Index) : unitVec (-(π/3)) * lat k = lat (k.1+k.2,-k.1) := by
  rw [unitVec,cos_neg,sin_neg,cos_pi_div_three,sin_pi_div_three]
  apply Complex.ext <;> norm_num [lat,lattice] <;>
    linarith only [congrArg (fun x : ℝ => (k.2:ℝ)*x) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]

theorem lat_turn (a : ℝ) (ha : ∀ k : Index, ∃ m, unitVec a * lat k = lat m)
    (n : ℕ) (k : Index) : ∃ m, unitVec (n*a) * lat k = lat m := by
  induction n with
  | zero => exact ⟨k,by simp [unitVec]⟩
  | succ n ih =>
    obtain ⟨r,er⟩ := ih
    obtain ⟨t,et⟩ := ha r
    refine ⟨t,?_⟩
    rw [Nat.cast_succ,add_mul,one_mul,add_comm,unit_add,mul_assoc,er,et]

theorem inverse_image_lat (k : Fin 6) (n : Index) :
    ∃ m : Index, unitVec (-turn k) * lat n = lat m := by
  rw [turn,←mul_neg]
  exact lat_turn _ (fun j => ⟨_,step_neg j⟩) _ _

theorem forward_side (k : Fin 6) :
    ∃ m : Index, unitVec (-turn k) * lat m = 2 := by
  obtain ⟨m,eq⟩ := lat_turn (π/3) (fun j => ⟨_,step_pos j⟩) k.val (1,0)
  refine ⟨m,?_⟩
  change unitVec (turn k) * lat (1,0) = lat m at eq
  rw [←eq,←mul_assoc,←unit_add,neg_add_cancel]
  norm_num [lat,lattice,unitVec]

theorem sector_choice (x : ℝ) (hx : -(π/6) ≤ x) (hx' : x ≤ 11*π/6) :
    ∃ k : Fin 6, x + -turn k ∈ sector := by
  by_cases h0 : x ≤ π/6
  · exact ⟨0,by norm_num [turn,sector]; constructor <;> linarith⟩
  by_cases h1 : x ≤ 3*π/6
  · exact ⟨1,by norm_num [turn,sector]; constructor <;> linarith⟩
  by_cases h2 : x ≤ 5*π/6
  · exact ⟨2,by norm_num [turn,sector]; constructor <;> linarith⟩
  by_cases h3 : x ≤ 7*π/6
  · exact ⟨3,by norm_num [turn,sector]; constructor <;> linarith⟩
  by_cases h4 : x ≤ 9*π/6
  · exact ⟨4,by norm_num [turn,sector]; constructor <;> linarith⟩
  exact ⟨5,by norm_num [turn,sector]; constructor <;> linarith⟩

theorem fold_vector (x : ℂ) :
    ∃ k : Fin 6, ∃ t ∈ sector, unitVec (-turn k) * x = (‖x‖:ℂ) * unitVec t := by
  have pol : (‖x‖:ℂ) * unitVec x.arg = x := by
    simpa only [unitVec,Complex.ofReal_cos,Complex.ofReal_sin] using Complex.norm_mul_cos_add_sin_mul_I x
  have angle : ∃ a : ℝ, -(π/6) ≤ a ∧ a ≤ 11*π/6 ∧ unitVec a = unitVec x.arg := by
    by_cases h : -(π/6) ≤ x.arg
    · exact ⟨x.arg,h,by linarith [Complex.arg_le_pi x,pi_pos],rfl⟩
    · exact ⟨x.arg+2*π,by linarith [Complex.neg_pi_lt_arg x,pi_pos],by linarith,unit_period _⟩
  obtain ⟨a,l,u,e⟩ := angle
  obtain ⟨k,h⟩ := sector_choice a l u
  refine ⟨k,_,h,?_⟩
  rw [unit_add,e,←mul_assoc,pol,mul_comm]
end Disk13
