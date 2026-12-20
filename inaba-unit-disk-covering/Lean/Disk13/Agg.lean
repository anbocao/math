import Disk13.Fast

/-! Integer evaluation over uniform grids and a bound valid on every point of
each subinterval. The sums are signed. The compiler uses the proved
tail-recursive implementations of Nat.fold and Nat.all. -/
namespace Disk13.Fast
open MeasureTheory Finset Real

theorem total_spec (n : ℕ) (f : ℕ → ℤ) :
    total n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    simp only [total, Nat.fold_succ]

theorem allN_spec (n : ℕ) (f : ℕ → Bool) :
    allN n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allN]
  | succ n ih =>
    have h : allN (n+1) f = (allN n f && f n) := Nat.all_succ _
    rw [h, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨l,r⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · exact l i lt
      · exact r
    · intro h'
      exact ⟨fun i hi => h' i (Nat.lt_succ_of_lt hi),h' n (Nat.lt_succ_self n)⟩

@[simp] theorem memo_size {α : Type*} (n : ℕ) (f : ℕ → α) :
    (memo n f).size = n := by simp [memo]

theorem memo_spec {α : Type*} [Inhabited α] (n : ℕ) (f : ℕ → α) (i : ℕ) (hi : i < n) :
    (memo n f)[i]! = f i := by
  rw [getElem!_pos _ _ (by simpa only [memo_size] using hi)]
  exact Array.getElem_ofFn _

theorem upper (n : ℕ) (hn : 0 < n) (a b : ℝ) (hab : a ≤ b) (g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume a b) (f : ℕ → ℤ) (d : ℝ) (hd : 0 < d)
    (bound : ∀ i < n, ∀ x ∈ Set.Icc a b,
       |x-(a+(b-a)*(2*(i:ℝ)+1)/(2*(n:ℝ)))| ≤ (b-a)/(2*(n:ℝ)) → g x ≤ (f i:ℝ)/d) :
    (∫ x in a..b, g x) ≤ (b-a)*((total n f:ℝ)/((n:ℝ)*d)) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  let w := (b-a)/(n:ℝ)
  have wn : 0 ≤ w := div_nonneg (sub_nonneg.mpr hab) hp.le
  let u := fun i : ℕ => a+w*(i:ℝ)
  have u0 : u 0 = a := by simp [u]
  have un : u n = b := by
    unfold u w
    rw [div_mul_cancel₀ _ hp.ne']
    ring
  have mu : Monotone u := by
    intro i j h
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast h) wn)
  have dec (i : ℕ) : u i ≤ u (i+1) := mu (Nat.le_succ i)
  have sub (i : ℕ) (hi : i < n) : Set.Icc (u i) (u (i+1)) ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc (u0 ▸ mu (Nat.zero_le i)) ((mu (Nat.succ_le_of_lt hi)).trans un.le)
  have int (i : ℕ) (hi : i < n) : IntervalIntegrable g volume (u i) (u (i+1)) :=
    hg.mono_set (by rw [Set.uIcc_of_le (dec i),Set.uIcc_of_le hab]; exact sub i hi)
  have eq := intervalIntegral.sum_integral_adjacent_intervals int
  rw [u0,un] at eq
  rw [← eq,total_spec,Int.cast_sum,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have lt := mem_range.mp hi
  have cen : a+(b-a)*(2*(i:ℝ)+1)/(2*(n:ℝ)) = u i+w/2 := by
    unfold u w
    field_simp
    ring
  have rad : (b-a)/(2*(n:ℝ)) = w/2 := by unfold w; ring
  have next : u (i+1) = u i+w := by dsimp [u]; push_cast; ring
  have small (x : ℝ) (hx : x ∈ Set.Icc (u i) (u (i+1))) : g x ≤ (f i:ℝ)/d := by
    apply bound i lt x (sub i lt hx)
    rw [cen,rad]
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  apply (intervalIntegral.integral_mono_on (dec i) (int i lt)
      (intervalIntegrable_const (c:=(f i:ℝ)/d)) small).trans
  rw [intervalIntegral.integral_const,smul_eq_mul,next,add_sub_cancel_left]
  unfold w
  apply le_of_eq
  field_simp
end Disk13.Fast
