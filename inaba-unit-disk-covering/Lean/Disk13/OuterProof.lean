import Disk13.Agg
import Disk13.FoldFan
import Disk13.OuterError
import Disk13.Range
import Disk13.Trig
import Disk13.Speed

/-! Certify an entire radial interval using one midpoint and the sum of valid
upper bounds on the angular cells of the fundamental wedge. -/
namespace Disk13.Fast
open Real

private theorem direction_error (n l : ℕ) (hl : l < n) :
    let w := direction n l
    ‖unitVec ((2*((l:ℤ):ℝ)+1)/(12*((n:ℤ):ℝ))*π) - ((w.1:ℝ)/10000000000:ℝ) -
      ((w.2:ℝ)/10000000000:ℝ)*Complex.I‖ ≤ 0.00000000021 := by
  let p : ℤ := 2*(l:ℤ)+1
  let q : ℤ := 12*(n:ℤ)
  have h := Trig.dir_bound p q 10000000000 (by unfold q; omega) (by norm_num)
    (by unfold p q; rw [abs_le]; omega)
  intro w
  have eq : Trig.decode w 10000000000 =
      ((w.1:ℝ)/10000000000:ℝ) + ((w.2:ℝ)/10000000000:ℝ)*Complex.I := by
    simp only [Trig.decode,Trig.vec,Complex.ofReal_div,Complex.ofReal_intCast]
    push_cast
    ring
  change ‖unitVec ((p:ℝ)/q*π) - Trig.decode w 10000000000‖ ≤ _ at h
  rw [eq,←sub_sub] at h
  unfold p q at h
  push_cast at h ⊢
  exact h.trans (by norm_num)

theorem holds_of_ok (n : ℕ) (a b r d u : ℤ) (g : V → ℤ)
    (hd : disp n a b r d = true)
    (ho : ok n u g r (dirs n) = true)
    (hg : ∀ x y : ℤ, ∀ v : ℂ, close v (fold x y).1 (fold x y).2 (d+8) →
      fan v ≤ (g (fold x y):ℝ)/100000000) :
    Holds a b u := by
  simp only [disp,decide_eq_true_eq] at hd
  obtain ⟨a0,ar,rb,bu,hn,d0,_,dt⟩ := hd
  simp only [ok,decide_eq_true_eq] at ho
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  intro R lo hi
  let f := fun i : ℕ => g (input r (dirs n)[i]!)
  have total_le : (total n f : ℝ) ≤ (u:ℝ)*n := by exact_mod_cast ho
  have bd := upper n hn 0 (π/6) (by positivity) _ (fan_int R) f 100000000 (by norm_num)
    (by
      intro l hl t _ ht
      let w := direction n l
      have he := direction_error n l hl
      have ht' : |t - (2*((l:ℤ):ℝ)+1)/(12*((n:ℤ):ℝ))*π| ≤ π/(12*((n:ℤ):ℝ)) := by
        push_cast
        rw [show (2*(l:ℝ)+1)/(12*(n:ℝ))*π =
            0+(π/6-0)*(2*(l:ℝ)+1)/(2*(n:ℝ)) by ring,
          show π/(12*(n:ℝ)) = (π/6-0)/(2*(n:ℝ)) by ring]
        exact ht
      have hv := outer_close a b r (max (r-a) (b-r)) n l w.1 w.2 R t
        ⟨a0,ar,rb,bu,le_max_left _ _,le_max_right _ _⟩ (by omega)
        ⟨lo,hi⟩ ht' he d ⟨d0,dt⟩
      have hy := outer_y_bound r w.1 w.2 _ ⟨a0.trans ar,rb.trans bu⟩ he
      obtain ⟨v,hv',close_v⟩ := fan_fold _ _ d _ hy hv
      simp only [f,dirs,memo_spec _ _ l hl,input,muldiv_eq]
      rw [←hv']
      exact hg _ _ v close_v)
  rw [fan_avg]
  apply (mul_le_mul_of_nonneg_left bd (by positivity : (0:ℝ) ≤ 6/π)).trans
  rw [sub_zero]
  field_simp
  linarith only [total_le]
end Disk13.Fast
