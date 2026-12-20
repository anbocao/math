import Disk13Calc
import Disk13.Bounded
/-!
Certified directions using exact integer arithmetic. The state holds one complex
Taylor term and the sum of all previous terms over a common positive denominator.
No divisions take place until the final conversion to the requested scale.
-/
namespace Disk13.Trig
open Real Finset

noncomputable def vec (x y : ℤ) : ℂ :=
  (x:ℂ) + (y:ℂ)*Complex.I

noncomputable def arg (p q : ℤ) : ℂ := ((p:ℂ) / (q:ℂ))*Complex.I

def Valid (p q : ℤ) (n : ℕ) (s : State) : Prop :=
  0 < s.d ∧
  vec s.x s.y = (s.d:ℂ) * (arg p q ^ n / (n.factorial:ℂ)) ∧
  vec s.u s.v = (s.d:ℂ) * (∑ j ∈ range n, arg p q ^ j / (j.factorial:ℂ))

theorem step_term (p q : ℤ) (s : State) (n : ℕ) (hq : 0 < q) :
    vec (step p q s n).x (step p q s n).y = (q:ℂ) * arg p q * vec s.x s.y := by
  have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have e : (q:ℂ) * arg p q = p * Complex.I := by
    unfold arg; field_simp
  rw [e]
  simp only [step,vec,Int.cast_mul,Int.cast_neg]
  linear_combination -(p:ℂ) * (s.y:ℂ) * Complex.I_sq

theorem step_sum (p q : ℤ) (s : State) (n : ℕ) :
    vec (step p q s n).u (step p q s n).v =
      ((n:ℂ)+1)*q * (vec s.u s.v + vec s.x s.y) := by
  simp only [step,vec,Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast]
  ring

theorem step_valid {p q : ℤ} {s : State} {n : ℕ} (hq : 0 < q) (h : Valid p q n s) :
    Valid p q (n+1) (step p q s n) := by
  obtain ⟨hd,x,y⟩ := h
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hcast : ((step p q s n).d:ℂ) = ((n:ℂ)+1)*q*s.d := by
    simp only [step,Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast]
  refine ⟨by simp only [step]; positivity,?_,?_⟩
  · rw [step_term p q s n hq,x,hcast,pow_succ,Nat.factorial_succ,Nat.cast_mul,
      Nat.cast_add,Nat.cast_one]
    field_simp
  · rw [step_sum,x,y,hcast,sum_range_succ]
    ring

theorem series_valid (p q : ℤ) (hq : 0 < q) (n : ℕ) : Valid p q n (series p q n) := by
  induction n with
  | zero => simp [series,init,Valid,vec]
  | succ n ih => exact step_valid hq ih

noncomputable def decode (u : ℤ × ℤ) (S : ℤ) : ℂ := vec u.1 u.2 / (S:ℂ)

theorem round_bound (u d S : ℤ) (hd : 0 < d) (hs : 0 < S) :
    |(u:ℝ) / d - (((u*S / d : ℤ):ℝ) / S)| ≤ 1 / (S:ℝ) := by
  have ds : 0 < (d:ℝ) := by exact_mod_cast hd
  have ss : 0 < (S:ℝ) := by exact_mod_cast hs
  have lo : (0:ℝ) ≤ ((u*S%d:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg (u*S) hd.ne'
  have hi : ((u*S%d:ℤ):ℝ) < d := by exact_mod_cast Int.emod_lt_of_pos (u*S) hd
  have e : ((u*S%d:ℤ):ℝ)+(d:ℝ)*((u*S/d:ℤ):ℝ)=(u:ℝ)*S := by
    exact_mod_cast Int.emod_add_mul_ediv (u*S) d
  apply abs_le.mpr
  constructor <;> field_simp <;> linarith

theorem decode_re (u : ℤ × ℤ) (S : ℤ) : (decode u S).re = (u.1:ℝ)/S := by
  unfold decode vec
  rw [show (S : ℂ)=((S:ℝ):ℂ) by simp,Complex.div_ofReal_re]
  simp

theorem decode_im (u : ℤ × ℤ) (S : ℤ) : (decode u S).im = (u.2:ℝ)/S := by
  unfold decode vec
  rw [show (S : ℂ)=((S:ℝ):ℂ) by simp,Complex.div_ofReal_im]
  simp

theorem round_state (s : State) (S : ℤ) (hd : 0 < s.d) (hs : 0 < S) :
    ‖decode (s.u,s.v) s.d - decode (quantize s S) S‖ ≤ 2 / (S:ℝ) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,decode_re,decode_im,quantize]
  apply (add_le_add (round_bound s.u s.d S hd hs) (round_bound s.v s.d S hd hs)).trans
  rw [←add_div]; norm_num

theorem rational_exp_bound (p q : ℤ) (n : ℕ) (hq : 0 < q)
    (h : |(p:ℝ)/q|/(n.succ:ℝ) ≤ 1/2) :
    ‖unitVec ((p:ℝ)/q) - decode ((series p q n).u,(series p q n).v) (series p q n).d‖ ≤
    |(p:ℝ)/q|^n / (n.factorial:ℝ) * 2 := by
  have harg : arg p q = (((p:ℝ) / q:ℝ):ℂ) * Complex.I := by simp [arg]
  have e : Complex.exp (arg p q) = unitVec ((p:ℝ)/q) := by
    rw [harg,Complex.exp_mul_I,unitVec,Complex.ofReal_cos,Complex.ofReal_sin]
  have hnorm : ‖arg p q‖ = |(p:ℝ)/q| := by
    rw [harg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hb := Complex.exp_bound' (x:=arg p q) (n:=n) (by rw [hnorm]; exact h)
  obtain ⟨d,_,b⟩ := series_valid p q hq n
  have hdn : ((series p q n).d:ℂ) ≠ 0 := by exact_mod_cast d.ne'
  rw [e,hnorm] at hb
  simp only [decode,b,mul_div_cancel_left₀ _ hdn]
  exact hb

theorem dirRad_bound (p q S : ℤ) (hq : 0 < q) (hs : 0 < S) (hp : |p| ≤ 7*q) :
    ‖unitVec ((p:ℝ)/q) - decode (dirRad p q S) S‖ ≤ 2 / (S:ℝ) + 2 / 10^17 := by
  have qpos : 0 < (q:ℝ) := by exact_mod_cast hq
  have a : |(p:ℝ)/q| ≤ 7 := by
    rw [abs_div,abs_of_pos qpos,div_le_iff₀ qpos]
    exact_mod_cast hp
  have h := rational_exp_bound p q 44 hq (by norm_num; linarith)
  have h' := round_state _ S (series_valid p q hq 44).1 hs
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h h').trans ?_)
  have hpow := pow_le_pow_left₀ (abs_nonneg _) a 44
  norm_num [Nat.factorial] at hpow ⊢
  linarith

theorem pi_interval :
    0 ≤ π - (piNum:ℝ)/piDen ∧ π - (piNum:ℝ)/piDen ≤ 1/10^18 := by
  norm_num [piNum,piDen]
  constructor <;> linarith [pi_gt_d20,pi_lt_d20]

theorem pi_round (p q : ℤ) (hq : 0 < q) (hp : |p| ≤ 2*q) :
    |(p:ℝ) / q * π - ((p*piNum : ℤ):ℝ) / ((q*piDen:ℤ):ℝ)| ≤ 2/10^18 := by
  have qpos : 0 < (q:ℝ) := by exact_mod_cast hq
  have a : |(p:ℝ)/q| ≤ 2 := by
    rw [abs_div,abs_of_pos qpos,div_le_iff₀ qpos]
    exact_mod_cast hp
  rw [Int.cast_mul,Int.cast_mul,← div_mul_div_comm,← mul_sub,abs_mul,abs_of_nonneg pi_interval.1]
  apply (mul_le_mul a pi_interval.2 pi_interval.1 (by norm_num)).trans
  norm_num

theorem dir_bound (p q S : ℤ) (hq : 0 < q) (hs : 0 < S) (hp : |p| ≤ 2*q) :
    ‖unitVec ((p:ℝ)/q*π) - decode (dir p q S) S‖ ≤ 2 / (S:ℝ) + 1 / 10^16 := by
  have hq' : 0 < q*piDen := mul_pos hq (by norm_num [piDen])
  have hp' : |p*piNum| ≤ 7*(q*piDen) := by
    rw [abs_mul]; norm_num [piNum,piDen]; linarith
  have h := (chord_le _ _).trans (pi_round p q hq hp)
  have h' := dirRad_bound _ _ S hq' hs hp'
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h h').trans ?_)
  linarith

end Disk13.Trig
