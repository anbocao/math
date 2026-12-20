import Disk13.LocalProof
import Disk13.TabProof

/-! Assemble the interval checks. The endpoints here are in millionths and
the upper bounds in hundred-millionths. Adjacent intervals are closed. -/
namespace Disk13.Fast

theorem block_sound (n m N count : ℕ) (a : ℤ)
    (hn : 6 ≤ n) (hm : 0 < m) (hc : 0 < count)
    (h : block (table n m 930) N count a = true) :
    Holds a (a+(count:ℤ)*800) 240000 := by
  unfold block at h
  apply grid_sound a 800 240000 count hc
  intro i hi
  have h' := (allN_spec _ _).mp h i hi
  simp only [Bool.and_eq_true] at h'
  obtain ⟨hd,ho⟩ := h'
  rw [show a+((i:ℤ)+1)*800 = a+(i:ℤ)*800+800 by ring]
  exact holds_of_ok N _ _ _ 566 240000 (look (table n m 930)) hd ho
    (look_bound n m 566 930 hn hm (by decide) (by decide) (by decide))

theorem core_sound (small : region 6000 14 240000 = true)
    (near : region 1940000 120 340000 = true)
    (rest : ordinary 100 12 = true) : CoreEstimate := by
  simp only [ordinary,Bool.and_eq_true] at rest
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := rest
  apply full_cover
  · exact region_sound 6000 14 240000 (by decide) small
  · exact block_sound 100 12 655 1225 20000 (by decide) (by decide) (by decide) a
  · exact block_sound 100 12 1310 1175 1000000 (by decide) (by decide) (by decide) b
  · exact region_sound 1940000 120 340000 (by decide) near
  · exact block_sound 100 12 1965 1175 2060000 (by decide) (by decide) (by decide) c
  · intro i hi
    have dd := (pAll_spec _ _).mp d i hi
    have h := block_sound 100 12 (655*(i+4)) 1250 (((i:ℤ)+3)*S)
      (by decide) (by decide) (by decide) dd
    rwa [show ((i:ℤ)+3)*S+(1250:ℕ)*800 = ((i:ℤ)+4)*S by unfold S; ring] at h

end Disk13.Fast
