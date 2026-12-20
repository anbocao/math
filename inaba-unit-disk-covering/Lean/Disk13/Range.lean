import Disk13.Agg

/-! A fixed-point covering of the radial domain. Each successful check bounds
the whole closed interval. Uneven splits use integer midpoints, and a
failed check with no interior midpoint remains a failure. -/
namespace Disk13.Fast

def Holds (a b u : ℤ) : Prop :=
  ∀ r : ℝ, (a:ℝ)/S ≤ r → r ≤ (b:ℝ)/S → avg (kernel (r:ℂ)) ≤ (u:ℝ)/100000000

theorem Holds.join {a b c u : ℤ} (left : Holds a b u) (right : Holds b c u) :
    Holds a c u := by
  intro r lo hi
  rcases le_total r ((b:ℝ)/S) with h|h
  · exact left r lo h
  · exact right r h hi

theorem bisect_sound (test : ℤ → ℤ → Bool) (a b u : ℤ) (fuel : ℕ)
    (hab : a < b)
    (sound : ∀ l r : ℤ, a ≤ l → l < r → r ≤ b → test l r = true → Holds l r u)
    (ok : bisect test a b fuel = true) : Holds a b u := by
  induction fuel generalizing a b with
  | zero => exact sound a b le_rfl hab le_rfl ok
  | succ k ih =>
    by_cases done : test a b = true
    · exact sound a b le_rfl hab le_rfl done
    simp only [bisect, if_neg done, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hm,hm'⟩,hl⟩,hr⟩ := ok
    exact (ih _ _ hm (fun l r al lr rm => sound l r al lr (rm.trans hm'.le)) hl).join
      (ih _ _ hm' (fun l r ml lr rb => sound l r (hm.le.trans ml) lr rb) hr)

theorem grid_sound (a d u : ℤ) (n : ℕ) (hn : 0 < n)
    (h : ∀ i : ℕ, i < n → Holds (a+(i:ℤ)*d) (a+((i:ℤ)+1)*d) u) :
    Holds a (a+(n:ℤ)*d) u := by
  induction n with
  | zero => omega
  | succ n ih =>
    have last := h n (Nat.lt_succ_self n)
    rw [Nat.cast_succ]
    by_cases z : n = 0
    · subst n
      simpa using last
    exact (ih (by omega) (fun i hi => h i (Nat.lt_succ_of_lt hi))).join last

theorem cover_sound (a d u : ℤ) (n : ℕ) (test : ℕ → Bool) (_hd : 0 < d) (hn : 0 < n)
    (sound : ∀ i : ℕ, i < n → test i = true → Holds (a+(i:ℤ)*d) (a+((i:ℤ)+1)*d) u)
    (ok : cover a d n test = true) : Holds a (a+(n:ℤ)*d) u :=
  grid_sound a d u n hn (fun i hi => sound i hi ((allN_spec n test).mp ok i hi))

theorem full_cover (short : Holds 6000 20000 240000)
    (first : Holds 20000 1000000 240000) (second : Holds 1000000 1940000 240000)
    (window : Holds 1940000 2060000 340000) (third : Holds 2060000 3000000 240000)
    (rest : ∀ i : ℕ, i < 45 → Holds (((i:ℤ)+3)*S) (((i:ℤ)+4)*S) 240000) : CoreEstimate := by
  have tail : Holds 3000000 48000000 240000 := by
    apply grid_sound 3000000 S 240000 45 (by decide)
    intro i hi
    convert rest i hi using 1 <;> unfold S <;> ring
  have lo := short.join (first.join second)
  have hi := third.join tail
  intro r a b
  constructor
  · rintro ⟨l,u⟩
    have h := window r (by norm_num [S]; linarith) (by norm_num [S]; linarith)
    norm_num at h ⊢
    exact h
  · intro out
    rcases le_total r 1.94 with l|l
    · have h := lo r (by norm_num [S]; linarith) (by norm_num [S]; linarith)
      norm_num at h ⊢
      exact h
    · have u : 2.06 ≤ r := le_of_not_ge (fun m => out ⟨l,m⟩)
      have h := hi r (by norm_num [S]; linarith) (by norm_num [S]; linarith)
      norm_num at h ⊢
      exact h
end Disk13.Fast
