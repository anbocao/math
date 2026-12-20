import Disk13.Boxes
noncomputable section
namespace Disk13
open Real Finset
attribute [local irreducible] nearIndices

theorem copy_distance (u v f e : ℂ) (k : Index) (d b q : ℝ) (hq : 0 ≤ q)
    (hu : ‖u-v‖ ≤ d) (hf : ‖f-e‖ ≤ b) :
    |‖u+lat k-(q:ℂ)*f‖-‖v+lat k-(q:ℂ)*e‖| ≤ d+q*b := by
  apply (abs_norm_sub_norm_le _ _).trans
  rw [show u+lat k-(q:ℂ)*f-(v+lat k-(q:ℂ)*e) = u-v-(q:ℂ)*(f-e) by ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq]
  exact add_le_add hu (mul_le_mul_of_nonneg_left hf hq)

theorem copy_outside (u f : ℂ) (k : Index) (h : k ∉ nearIndices) (q : ℝ)
    (hq : 0 ≤ q) (h2 : q ≤ 2) (hu : ‖u‖ ≤ 48) (hf : ‖f‖ = 1) :
    q ≤ ‖u+lat k-(q:ℂ)*f‖ := by
  have l : 52 < ‖lat k‖ := lt_of_not_ge (fun v => h (index_near k v))
  have j := norm_sub_le (u+lat k) u
  rw [add_sub_cancel_left] at j
  have m := norm_sub_norm_le (u+lat k) ((q:ℂ)*f)
  rw [norm_mul,hf,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq] at m
  linarith

theorem box_loss (r a t : ℝ) (hr : 0 ≤ r) (h48 : r ≤ 48) (ht : t ∈ sector)
    (v e : ℂ) (d b q : ℝ) (hu : ‖unitVec a*(r:ℂ)-v‖ ≤ d) (he : ‖unitVec t-e‖ ≤ b)
    (hq : 0 ≤ q) (h2 : q ≤ 2)
    (h : q = 0 ∨ (q*(e.re+b) ≤ 1 ∧
      ∀ k ∈ nearIndices, q+d+q*b ≤ ‖v+lat k-(q:ℂ)*e‖)) :
    eroded q ≤ rayLoss (r:ℂ) (a,t) := by
  rcases h with h|⟨hcap,hc⟩
  · rw [h,show eroded 0 = 0 by norm_num [eroded]]
    exact (ray_bounds _ _).1
  have low : q ≤ radius (r:ℂ) (a,t) := by
    apply le_ciInf
    intro k
    apply threshold_copy _ _ (unit_norm t) q hq h2
    change q ≤ ‖unitVec a*(r:ℂ)+lat k-(q:ℂ)*unitVec t‖
    by_cases small : k ∈ nearIndices
    · linarith [(abs_le.mp (copy_distance _ _ _ _ k _ _ q hq hu he)).1,hc k small]
    · apply copy_outside _ _ k small q hq h2 _ (unit_norm t)
      rw [norm_mul,unit_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
      exact h48
  have up : q ≤ H t := by
    rw [(H_sector _ ht).1]
    exact (le_div_iff₀ (cos_pos_of_mem_Ioo (sector_mem ht))).mpr
      ((mul_le_mul_of_nonneg_left (unit_re_close _ _ _ he).2 hq).trans hcap)
  have g := pow_le_pow_left₀ hq (le_min low up) 2
  exact max_le_max le_rfl (div_le_div_of_nonneg_right (sub_le_sub g (le_refl (1:ℝ))) (by norm_num))

theorem box_sound (r a t : ℝ) (hr : 0 ≤ r) (h48 : r ≤ 48) (ht : t ∈ sector)
    (v e : ℂ) (d b cost : ℝ) (hu : ‖unitVec a*(r:ℂ)-v‖ ≤ d) (he : ‖unitVec t-e‖ ≤ b)
    (h : BoxProof v e d b cost) : kernel (r:ℂ) (a,t) ≤ cost := by
  rcases h with ⟨hn,k,_,hk⟩ | ⟨P,q,hP,hp,hq,h2,hc,z⟩
  · have c := (abs_le.mp (copy_distance _ _ _ _ k _ _ 1 (by norm_num) hu he)).2
    rw [Complex.ofReal_one,one_mul,one_mul,one_mul] at c
    have h0 := below_one r a t k (by linarith)
    simp only [kernel,if_neg (not_le.mpr h0)]; exact hn
  · have l := box_loss r a t hr h48 ht v e d b q hu he hq h2 hc
    have p := bound_price t ht e b P he hP hp
    apply le_trans _ z
    simp only [kernel]
    split
    · exact max_le_max (by linarith) (by linarith)
    · rename_i off
      rw [loss_off _ _ off] at l
      exact le_max_of_le_left (by linarith)
end Disk13
