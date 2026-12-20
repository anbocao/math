import Disk13.Geometry
noncomputable section
namespace Disk13
open Finset SimpleGraph Real

def charge (p l : ℝ) : ℝ := if 0 < l then max (p-l) ((p-l)/12) else 0

theorem signed_row (s : Finset Idx) (hs : s.card ≤ 12) (p L : ℝ) (l : Idx → ℝ)
    (h : ∀ j ∈ s, l j ≤ L) (hit : ∃ j ∈ s, l j = L ∧ 0 < L) :
    p - L ≤ ∑ j ∈ s, charge p (l j) := by
  by_cases b : L ≤ p
  · obtain ⟨j,hj,eq,pos⟩ := hit
    have hj' : p-L ≤ charge p (l j) := by
      rw [eq, charge, if_pos pos]
      exact le_max_left _ _
    refine hj'.trans (single_le_sum (f:=fun k => charge p (l k)) ?_ hj)
    intro k hk
    simp only [charge]
    split
    · exact le_max_of_le_left (sub_nonneg.mpr ((h k hk).trans b))
    · exact le_rfl
  · have hs' : (s.card : ℝ) ≤ 12 := by exact_mod_cast hs
    calc
      p-L ≤ ∑ _j ∈ s, (p-L)/12 := by
        rw [sum_const,nsmul_eq_mul]
        nlinarith
      _ ≤ _ := by
        refine sum_le_sum fun j hj => ?_
        unfold charge
        split
        · exact le_max_of_le_right (by linarith [h j hj])
        · linarith

def ordered (s : Finset Idx) (f : Idx → Idx → ℝ) : ℝ := ∑ i ∈ s, ∑ j ∈ s.erase i, f i j

def PairBounds (p : Cloud) (s : Finset Idx) (f : Idx → Idx → ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s.erase i,
    (band (dist (p i) (p j)) → f i j ≤ 0.0034) ∧
    (¬band (dist (p i) (p j)) → f i j ≤ 0.0024)

theorem pair_sum (p : Cloud) (s : Finset Idx) (f : Idx → Idx → ℝ)
    (h : PairBounds p s f) : ordered s f ≤ 0.4864 := by
  classical
  let G := graph p
  let c : Idx → Idx → ℝ := fun i j => 0.0024 + if j ∈ G.neighborFinset i then 0.001 else 0
  have hc (i j : Idx) : 0 ≤ c i j := by unfold c; split <;> norm_num
  have step : ordered s f ≤ ordered univ c := by
    unfold ordered
    refine le_trans (b := ∑ i ∈ s, ∑ j ∈ s.erase i, c i j) ?_ ?_
    · refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      unfold c
      simp only [mem_neighborFinset]
      split
      · rename_i e; linarith [(h i hi j hj).1 e]
      · rename_i e; linarith [(h i hi j hj).2 e]
    · refine le_trans (b := ∑ i ∈ s, ∑ j ∈ univ.erase i, c i j) ?_ ?_
      · exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg
          (erase_subset_erase _ (subset_univ _)) (fun j _ _ => hc i j)
      · exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun i _ _ => sum_nonneg fun j _ => hc i j)
  have row (i : Idx) : ∑ j ∈ univ.erase i, c i j =
      12*0.0024 + (G.degree i : ℝ)*0.001 := by
    have eq : univ.erase i ∩ G.neighborFinset i = G.neighborFinset i := by
      apply inter_eq_right.mpr
      intro j hj
      rw [mem_neighborFinset] at hj
      exact mem_erase.mpr ⟨hj.ne.symm,mem_univ _⟩
    unfold c
    rw [sum_add_distrib,sum_ite_mem,eq,sum_const,sum_const,card_neighborFinset_eq_degree]
    simp [nsmul_eq_mul, Idx]
  have hdeg : (∑ i, G.degree i) ≤ 112 := by
    rw [sum_degrees_eq_twice_card_edges]
    exact Nat.mul_le_mul_left 2 (edge_bound p)
  have he : ((∑ i, G.degree i : ℕ) : ℝ) ≤ 112 := by exact_mod_cast hdeg
  apply step.trans
  unfold ordered
  simp_rw [row]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul,←Nat.cast_sum]
  rw [show (univ : Finset Idx).card = 13 by simp [Idx]]
  push_cast at he ⊢
  linarith

theorem threshold_subset (s : Finset Idx) :
    threshold ≤ s.card * priceTotal - s.card * (2*√3-π) + 2*√3 := by
  have e : s.card ≤ 13 := by simpa [Idx] using card_le_univ s
  have e' : (s.card : ℝ) ≤ 13 := by exact_mod_cast e
  have a := Real.arctan_nonneg.mpr (show (0:ℝ) ≤ 239⁻¹ by norm_num)
  have b := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have rt : (1.73:ℝ) ≤ √3 := by
    nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have k : priceTotal ≤ 2*√3-π := by
    unfold priceTotal
    rw [one_div]
    linarith only [a,b,rt,Real.pi_gt_d20,Real.pi_lt_d20]
  unfold threshold
  nlinarith [mul_nonneg (sub_nonneg.mpr e') (sub_nonneg.mpr k)]
end Disk13
