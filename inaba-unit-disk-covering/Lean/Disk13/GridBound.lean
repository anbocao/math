import Disk13.Pack
import Disk13.PriceBin
import Disk13.Trig
import Disk13.Agg
import Disk13.Sym

/-! Coarse exclusion permits us to omit a whole block of fine intervals.
Only the remaining blocks require separate fine estimates. All sums are
signed, so the final conversion uses both a lower and an upper bound on π. -/
namespace Disk13.Fast
open MeasureTheory Real Finset

private theorem block_sum (n m : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ range (n*m), f j = ∑ i ∈ range n, ∑ j ∈ range m, f (i*m+j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]

private theorem nested {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {a b x : ℝ} (hab : a ≤ b) (j : ℕ)
    (h : |x - (a+(b-a)*(2*(j:ℝ)+1)/(2*((n*m:ℕ):ℝ)))| ≤ (b-a)/(2*((n*m:ℕ):ℝ))) :
    |x - (a+(b-a)*(2*((j/m:ℕ):ℝ)+1)/(2*(n:ℝ)))| ≤ (b-a)/(2*(n:ℝ)) := by
  let w := (b-a)/(2*((n*m:ℕ):ℝ))
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have e : (b-a)/(2*(n:ℝ)) = w*(m:ℝ) := by
    unfold w
    push_cast
    field_simp
  have lo : ((j/m:ℕ):ℝ)*(m:ℝ) ≤ j := by exact_mod_cast Nat.div_mul_le_self j m
  have hi : (j:ℝ)+1 ≤ (((j/m:ℕ):ℝ)+1)*(m:ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (j/m)))
  rw [mul_div_right_comm, e]
  rw [mul_div_right_comm] at h
  change |x - (a + w*(2*(j:ℝ)+1))| ≤ w at h
  rw [abs_le] at *
  constructor
  · linarith only [h.1,mul_le_mul_of_nonneg_left lo hw]
  · linarith only [h.2,mul_le_mul_of_nonneg_left hi hw]

private def entry (n m k : ℕ) (d : ℤ) (cs : List Copy) (j : ℕ) : ℤ :=
  let a := ((rays n)[k]!)[(j/m)]!
  if sweep a (d+1) cs a.m < 0 then 0 else value ((rays (n*m))[k]!)[j]! cs d

private theorem total_entry (n m k : ℕ) (hm : 0 < m) (d : ℤ) (cs : List Copy) :
    total (n*m) (entry n m k d cs) = subtotal (rays n) (rays (n*m)) n m k d cs := by
  unfold subtotal
  dsimp only
  rw [total_spec, block_sum, total_spec]
  apply sum_congr rfl
  intro i _
  let a := ((rays n)[k]!)[i]!
  have quo (j : ℕ) (hj : j ∈ range m) : (i*m+j)/m = i := by
    rw [Nat.mul_comm i m,Nat.mul_add_div hm,Nat.div_eq_of_lt (mem_range.mp hj),add_zero]
  change _ = if sweep a (d+1) cs a.m < 0 then 0 else _
  split
  · rename_i h
    apply sum_eq_zero
    intro j hj
    simp only [entry,quo j hj,a] at *
    rw [if_pos h]
  · rename_i h
    unfold portion
    dsimp only
    rw [total_spec]
    apply sum_congr rfl
    intro j hj
    simp only [entry,quo j hj,a] at *
    rw [if_neg h]

private theorem rays_get (n k i : ℕ) (hk : k < 6) (hi : i < n) :
    ((rays n)[k]!)[i]! = ray n k i := by
  unfold rays
  rw [memo_spec _ _ _ hk,memo_spec _ _ _ hi]

private theorem round_pi (v den : ℤ) (hd : 0 < den) :
    π * (v:ℝ) / den ≤
    (((v * (if 0 ≤ v then 3141593 else 3141592) * 100 + den - 1) / den : ℤ) : ℝ)/100000000 := by
  let a := v * (if 0 ≤ v then 3141593 else 3141592) * 100
  let z := (a+den-1)/den
  have q : a ≤ den * z := by
    have qt := Int.mul_ediv_add_emod (a+den-1) den
    have rt := Int.emod_lt_of_pos (a+den-1) hd
    unfold z
    omega
  have qr : (a:ℝ) ≤ (den:ℝ)*z := by exact_mod_cast q
  have pa : π * (v:ℝ) * 100000000 ≤ (a:ℝ) := by
    unfold a
    split
    · rename_i hv
      push_cast
      have hv' : 0 ≤ (v:ℝ) := by exact_mod_cast hv
      linarith only [mul_le_mul_of_nonneg_right (show π ≤ 3.141593 by linarith [pi_lt_d20]) hv']
    · rename_i hv
      push_cast
      have hv' : (v:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hv).le
      linarith only [mul_le_mul_of_nonpos_right (show 3.141592 ≤ π by linarith [pi_gt_d20]) hv']
  change _ ≤ (z:ℝ)/100000000
  rw [div_le_div_iff₀ (by exact_mod_cast hd) (by norm_num),mul_comm (z:ℝ)]
  exact pa.trans qr

theorem grid_bound (v : ℂ) (x y d : ℤ) (n m : ℕ) (hn : 6 ≤ n) (hm : 0 < m)
    (local_bound : ∀ N : ℕ, 6 ≤ N → ∀ k < (6:ℕ), ∀ i < N, ∀ t ∈ sector,
      |t - (-(π/6)+(π/6- -(π/6))*(2*(i:ℝ)+1)/(2*(N:ℝ)))| ≤ (π/6- -(π/6))/(2*(N:ℝ)) →
        kernel v (k*(π/3),t) ≤ (value (ray N k i) (copies x y) d:ℝ)/(12*S)) :
    fan v ≤ (evalFan (rays n) (rays (n*m)) n m d x y : ℝ)/100000000 := by
  have hn' : 0 < n := by omega
  have hnm : 6 ≤ n*m := hn.trans (Nat.le_mul_of_pos_right n hm)
  have hab : -(π/6) ≤ π/6 := by linarith [pi_pos]
  let cs := copies x y
  let row := fun k => subtotal (rays n) (rays (n*m)) n m k d cs
  let den : ℤ := 36*n*m*1000000
  have hd : 0 < den := by unfold den; positivity
  have row_bound (k : ℕ) (hk : k < 6) :
      integralRow v (k*(π/3)) ≤ π*(row k:ℝ)/den := by
    let g := fun t => kernel v (k*(π/3),t)
    have hg : IntervalIntegrable g volume (-(π/6)) (π/6) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (row_integrable v _)
    have h := upper (n*m) (by positivity) _ _ hab g hg (entry n m k d cs)
      (12*S) (by norm_num [S]) (by
        intro j hj t ht he
        have hi := (Nat.div_lt_iff_lt_mul hm).mpr hj
        simp only [entry, rays_get _ _ _ hk hi, rays_get _ _ _ hk hj]
        split
        · rename_i h0
          have hval : value (ray n k (j/m)) cs d = 0 := by simp only [value,if_pos h0]
          rw [←hval]
          exact local_bound n hn k hk _ hi t ht (nested hn' hm hab j he)
        · exact local_bound (n*m) hnm k hk j hj t ht he)
    rw [intervalIntegral.integral_of_le hab, ←integral_Icc_eq_integral_Ioc,
        total_entry n m k hm d cs] at h
    apply h.trans
    change (π/6- -(π/6))*((row k:ℝ)/(((n*m:ℕ):ℝ)*(12*S))) ≤ _
    apply le_of_eq
    unfold den S
    push_cast
    field_simp
    ring
  apply le_trans (b := ∑ k ∈ range 6, π * (row k : ℝ)/den)
  · exact sum_le_sum fun k hk => row_bound k (mem_range.mp hk)
  rw [←sum_div, ←mul_sum, ←Int.cast_sum, ←total_spec]
  exact round_pi (total 6 row) den hd

end Disk13.Fast
