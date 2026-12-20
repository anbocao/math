import Disk13.Area
/-!
This reduction takes RadialEstimate as an explicit parameter. The proof in
Disk13.lean supplies it via radial_of_compact and compact_of_core.
The cell integral is proved by Disk13.cell_formula.
After averaging the rotation variable over a whole turn, only one signed
sector of the hexagon is needed. The normalization is in Disk13.Price.
-/
noncomputable section
namespace Disk13
open Finset Real MeasureTheory

/-- Pair estimate for arbitrary initial direction. -/
def RadialEstimate : Prop :=
  ∀ v : ℂ, 0 < ‖v‖ → ‖v‖ ≤ 48 →
    (band ‖v‖ → avg (kernel v) ≤ 0.0034) ∧
    (¬band ‖v‖ → avg (kernel v) ≤ 0.0024)

theorem loss_off (v : ℂ) (z : Ang) (h : ¬ 1 ≤ radius v z) : rayLoss v z = 0 := by
  have a : 0 ≤ min (radius v z) (H z.2) := le_min (radius_nonneg _ _) (le_max_left _ _)
  have b : min (radius v z) (H z.2) < 1 := lt_of_le_of_lt (min_le_left _ _) (lt_of_not_ge h)
  exact max_eq_left (by nlinarith)

theorem dominated (v : ℂ) (z : Ang) : charge (price z.2) (rayLoss v z) ≤ kernel v z := by
  have hp : 0 ≤ price z.2 := le_min (by norm_num) (by positivity)
  by_cases h : 1 ≤ radius v z
  · simp only [kernel,if_pos h,charge]
    split
    · exact le_rfl
    · exact le_max_of_le_left (by linarith)
  · simp [kernel,charge,h,loss_off v z h]

theorem pointwise (p : Cloud) (s : Finset Idx) (i : Idx) (hi : i ∈ s)
    (bad : ¬Covered p s) (z : Ang) :
    price z.2 - losses p s i z ≤ ∑ j ∈ s.erase i, kernel (p j-p i) z := by
  have hc : (s.erase i).card ≤ 12 := by
    have e : s.card ≤ 13 := by simpa [Idx] using card_le_univ s
    rw [card_erase_of_mem hi]
    omega
  obtain ⟨k,hk,hit⟩ := witness p s bad i z
  have hn : (s.erase i).Nonempty := ⟨k,hk⟩
  let f := fun j => rayLoss (p j-p i) z
  have eq : losses p s i z = (s.erase i).sup' hn f := dif_pos hn
  have hs (j) (hj : j ∈ s.erase i) : f j ≤ losses p s i z := by
    rw [eq]
    exact le_sup' f hj
  by_cases pos : 0 < losses p s i z
  · refine le_trans (signed_row _ hc _ _ f hs ?_) (sum_le_sum fun j _ => dominated _ _)
    obtain ⟨j,hj,h⟩ := exists_mem_eq_sup' hn f
    exact ⟨j,hj,(eq.trans h).symm,pos⟩
  · have hp : 0 ≤ price z.2 := le_min (by norm_num) (by positivity)
    have nn : ∀ j ∈ s.erase i, 0 ≤ kernel (p j-p i) z := by
      intro j hj
      have le : rayLoss (p j-p i) z ≤ losses p s i z := hs j hj
      simp only [kernel]
      split
      · exact le_max_of_le_left (by linarith)
      · exact le_rfl
    refine le_trans ?_ (single_le_sum (f:=fun j => kernel (p j-p i) z) nn hk)
    simp only [kernel,if_pos hit]
    exact le_max_of_le_left (sub_le_sub_left (hs k hk) _)

theorem row_bound (p : Cloud) (s : Finset Idx) (i : Idx) (hi : i ∈ s)
    (bad : ¬ Covered p s) :
    priceTotal - avg (losses p s i) ≤ ∑ j ∈ s.erase i, avg (kernel (p j-p i)) := by
  have il := losses_integrable p s i
  have ik : ∀ j ∈ s.erase i, Integrable (kernel (p j-p i)) angles := fun _ _ => kernel_integrable _
  have hh := Filter.Eventually.of_forall (f:=ae angles) (pointwise p s i hi bad)
  have he := integral_mono_ae (price_integrable.sub il)
    (integrable_finset_sum _ (f:=fun j => kernel (p j-p i)) ik) hh
  simp only [Pi.sub_apply] at he
  rw [integral_sub price_integrable il,integral_finset_sum _ ik] at he
  rw [←avg_price]
  unfold avg
  rw [←mul_sub,←mul_sum]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem thirteen_from_radial (est : RadialEstimate)
    (p : Cloud) (hp : Function.Injective p) : Covered p univ := by
  apply reduce_diameter
  intro s small
  by_contra h
  have loss := loss_bound cell_formula p hp s h
  let f := fun i j => avg (kernel (p j-p i))
  have d (i) (hi : i ∈ s) (j) (hj : j ∈ s.erase i) :
      0 < ‖p j-p i‖ ∧ ‖p j-p i‖ ≤ 48 := by
    obtain ⟨hne,hmem⟩ := mem_erase.mp hj
    rw [←dist_eq_norm_sub]
    exact ⟨dist_pos.mpr (hp.ne hne),small j hmem i hi⟩
  have ub : PairBounds p s f := by
    intro i hi j hj
    obtain ⟨a,b⟩ := d i hi j hj
    rw [dist_comm,dist_eq_norm_sub]
    exact est _ a b
  have lb : ∑ i ∈ s, (priceTotal - avg (losses p s i)) ≤ ordered s f := by
    exact sum_le_sum fun i hi => row_bound p s i hi h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at lb
  linarith only [lb,loss,threshold_subset s,threshold_lower,pair_sum p s f ub]
end Disk13
