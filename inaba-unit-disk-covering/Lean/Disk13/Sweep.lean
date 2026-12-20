import Disk13.NatStepProof
import Disk13.Pack
import Disk13.PriceBin
import Disk13.Trig
import Disk13.Agg
import Disk13.Inner
import Disk13.SymBound
import Disk13.PackProof
/-! A sweep either witnesses a strict exclusion or returns a nonnegative
lower bound valid for every copy represented in its list. -/
namespace Disk13.Fast
open Real

private theorem sweep_sound (v : ℂ) (d : ℤ) (t t₀ : ℝ) (a : Ray)
    (hd : 0 ≤ d ∧ d ≤ 5000) (hB : 0 ≤ a.b ∧ a.b ≤ 100000)
    (he : ‖unitVec t₀-vec (a.x,a.y)‖ ≤ 0.0000021)
    (ht : |t-t₀| ≤ (a.b:ℝ)/S) (cs : List Copy) (m : ℤ) (hm : 0 ≤ m ∧ m ≤ S)
    (hc : ∀ w ∈ cs, w.n = w.x*w.x + w.y*w.y ∧ ‖vec (w.x,w.y)‖ ≤ 2.32 ∧
      ∃ j : Index, close (v+lat j) w.x w.y d) :
    let s := sweep a d cs m
    (s < 0 → ∃ j : Index, ‖v+lat j-unitVec t‖ < 1) ∧
    (0 ≤ s → s ≤ m ∧ ∀ w ∈ cs, ∀ q : ℂ, close q w.x w.y d →
      (s:ℝ)/S ≤ eroded (copyRadius (unitVec t) q)) := by
  induction cs generalizing m with
  | nil =>
    simp only [sweep]
    exact ⟨fun h => absurd h (not_lt.mpr hm.1),fun _ => ⟨le_rfl,by simp⟩⟩
  | cons w ws ih =>
    obtain ⟨wn,len,j,hj⟩ := hc w (by simp)
    let z := step w a.x a.y a.b d m
    have localStep (q : ℂ) (hq : close q w.x w.y d) :=
      step_sound w a.x a.y a.b d m t t₀ q wn len hm hd hB hq he ht
    obtain ⟨hz,neg,_⟩ := localStep _ hj
    by_cases hit : step w a.x a.y a.b d m < 0
    · simp only [sweep, stepN_eq, if_pos hit]
      exact ⟨fun _ => ⟨j,neg hit⟩,by intro h; omega⟩
    have hz0 := le_of_not_gt hit
    obtain ⟨hit',lower⟩ := ih z ⟨hz0,hz.trans hm.2⟩
      (fun u hu => hc u (List.mem_cons_of_mem _ hu))
    simp only [sweep, stepN_eq, if_neg hit]
    refine ⟨hit',fun h => ?_⟩
    obtain ⟨hs,hs'⟩ := lower h
    refine ⟨hs.trans hz,?_⟩
    intro w' hw q hq
    rcases List.mem_cons.mp hw with eq|mem
    · subst w'
      have bound := (localStep q hq).2.2 hz0
      exact le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hs) (by positivity)) bound
    · exact hs' w' mem q hq

theorem sweep_exclude (v : ℂ) (x y d : ℤ) (t t₀ : ℝ) (k : ℕ) (a : Ray)
    (hb : inside x y = true) (hd : 0 ≤ d ∧ d ≤ 2000) (hv : close v x y d)
    (_hθ : t ∈ sector) (hB : 0 ≤ a.b ∧ a.b ≤ 100000)
    (he : ‖unitVec (t₀-k*(π/3))-vec (a.x,a.y)‖ ≤ 0.0000021)
    (ht : |t-t₀| ≤ (a.b:ℝ)/S) (hm : 0 ≤ a.m ∧ a.m ≤ S)
    (hit : sweep a (d+1) (copies x y) a.m < 0) :
    kernel v (k*(π/3),t) = 0 := by
  have h := sweep_sound v (d+1) (t-k*(π/3)) (t₀-k*(π/3)) a (by omega) hB he
    (by rwa [sub_sub_sub_cancel_right]) _ a.m hm (pack_valid v x y d hb hd hv).1
  obtain ⟨j,near⟩ := h.1 hit
  exact kernel_rot_exclude v k t j near

theorem sweep_bound (v : ℂ) (x y d : ℤ) (t t₀ : ℝ) (k : ℕ) (a : Ray)
    (hb : inside x y = true) (hd : 0 ≤ d ∧ d ≤ 2000) (hv : close v x y d)
    (hθ : t ∈ sector) (hB : 0 ≤ a.b ∧ a.b ≤ 100000)
    (he : ‖unitVec (t₀-k*(π/3))-vec (a.x,a.y)‖ ≤ 0.0000021)
    (ht : |t-t₀| ≤ (a.b:ℝ)/S)
    (hl : 0 ≤ a.m ∧ a.m ≤ S ∧ (a.m:ℝ)/S ≤ eroded (H t) ∧ 0 ≤ a.p ∧ price t ≤ (a.p:ℝ)/S) :
    kernel v (k*(π/3),t) ≤ (value a (copies x y) d:ℝ)/(12*S) := by
  obtain ⟨hm,hm',hcap,hp⟩ := hl
  obtain ⟨hc,all⟩ := pack_valid v x y d hb hd hv
  have h := sweep_sound v (d+1) (t-k*(π/3)) (t₀-k*(π/3)) a (by omega) hB he
    (by rwa [sub_sub_sub_cancel_right]) _ a.m ⟨hm,hm'⟩ hc
  refine fan_point v k t (sweep a (d+1) (copies x y) a.m) a.p hθ hp h.1 ?_
  intro hs
  obtain ⟨le,low⟩ := h.2 hs
  have cap := (div_le_div_of_nonneg_right (Int.cast_le.mpr le) (by positivity)).trans hcap
  refine ⟨cap,fun j => ?_⟩
  rcases all j with far|⟨w,mem,near⟩
  · exact cap.trans (far_cap _ _ _ hθ far)
  · exact low w mem _ near

end Disk13.Fast
