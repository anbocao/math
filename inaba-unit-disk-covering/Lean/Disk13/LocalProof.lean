import Disk13.Range
import Disk13.OuterProof
import Disk13.GridBound
import Disk13.RayProof
import Disk13.ParProof

/-! Local checks refine inconclusive radial intervals and choose different
angular meshes at each scale. The mesh only has to meet the bounds required
by the verified inner and outer integration procedures. -/
namespace Disk13.Fast

theorem localTest_sound (n m : ℕ) (a b u : ℤ) (hn : 6 ≤ n) (hm : 0 < m)
    (h : localTest n m (rays n) (rays (n*m)) a b u = true) :
    Holds a b u := by
  simp only [localTest,Bool.and_eq_true] at h
  obtain ⟨hd,ho⟩ := h
  refine holds_of_ok _ _ _ _ _ _ _ hd ho ?_
  intro x y v hv
  simp only [disp,decide_eq_true_eq] at hd
  exact grid_bound v _ _ _ n m hn hm
    (ray_bound v _ _ _ (inside_fold x y) (by omega) hv)

theorem localAt_sound (n : ℕ) (a b u : ℤ) (hn : 6 ≤ n)
    (h : localAt n a b u = true) : Holds a b u :=
  localTest_sound n 10 a b u hn (by decide) h

theorem adaptive_sound (a b u : ℤ) (h : adaptive a b u = true) : Holds a b u := by
  simp only [adaptive] at h
  split_ifs at h <;> exact localAt_sound _ _ _ _ (by decide) h

theorem region_sound (a : ℤ) (n : ℕ) (u : ℤ) (hn : 0 < n)
    (h : region a n u = true) : Holds a (a+(n:ℤ)*1000) u := by
  unfold region at h
  apply grid_sound a 1000 u n hn
  intro i hi
  have entry := (pAll_spec n _).mp h i hi
  rw [show a+((i:ℤ)+1)*1000 = a+(i:ℤ)*1000+1000 by ring]
  exact bisect_sound (fun x y => adaptive x y u) _ _ _ 8 (by omega)
    (fun l r _ _ _ => adaptive_sound l r u) entry
end Disk13.Fast
