import Disk13.Examples

/-! Extending the indexed covering theorem to arbitrary finite sets, with
strict separation of the centers and pairwise disjoint closed disks. -/
namespace Disk13
open Filter Topology Finset

/-- Because each point is strictly inside its disk, the finitely many
centers can be dilated by the same factor slightly greater than one. -/
theorem strict_centers (p : Cloud) (h : Covered p univ) :
    ∃ c : Cloud, (∀ i, dist (p i) (c i) < 1) ∧
      ∀ i j, c i ≠ c j → 2 < dist (c i) (c j) := by
  obtain ⟨c, near, apart⟩ := h
  have stable : ∀ᶠ r : ℝ in 𝓝 1, ∀ i, dist (p i) (r • c i) < 1 := by
    apply eventually_all.mpr
    intro i
    have hcont : ContinuousAt (fun r : ℝ => dist (p i) (r • c i)) 1 :=
      continuousAt_const.dist (continuousAt_id.smul continuousAt_const)
    exact hcont.eventually_lt continuousAt_const (by simpa using near i (mem_univ i))
  have right : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hr'⟩ := (right.and (stable.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨fun i => r • c i, hr', ?_⟩
  intro i j hij
  rcases apart i (mem_univ i) j (mem_univ j) with he|hd
  · exact False.elim (hij (congrArg (fun z : ℂ => r • z) he))
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r)]
  nlinarith

/-- Pad to exactly thirteen distinct points, then keep only the centers
assigned to the original points. -/
theorem finite_strict_of_thirteen (h : ∀ p : Cloud, Function.Injective p → Covered p univ)
    (P : Finset ℂ) (hp : P.card ≤ 13) :
    ∃ C : Finset ℂ, C.card ≤ P.card ∧ (∀ x ∈ P, ∃ c ∈ C, dist x c < 1) ∧
      (∀ c ∈ C, ∀ d ∈ C, c ≠ d → 2 < dist c d) := by
  classical
  obtain ⟨Q, sub, card⟩ := Infinite.exists_superset_card_eq P 13 hp
  let e : Q ≃ Idx := Finset.equivFinOfCardEq card
  let p : Cloud := fun i => (e.symm i).val
  have hinj : Function.Injective p := Subtype.val_injective.comp e.symm.injective
  obtain ⟨c,near,apart⟩ := strict_centers p (h p hinj)
  let idx : P → Idx := fun x => e ⟨x.val,sub x.property⟩
  let f : P → ℂ := fun x => c (idx x)
  refine ⟨P.attach.image f, card_image_le.trans (by simp), ?_, ?_⟩
  · intro x hx
    let y : P := ⟨x,hx⟩
    refine ⟨f y,mem_image.mpr ⟨y,mem_attach _ _,rfl⟩,?_⟩
    simpa [p,idx,f,y] using near (idx y)
  · intro u hu v hv huv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    exact apart (idx x) (idx y) huv

theorem finite_of_thirteen (h : ∀ p : Cloud, Function.Injective p → Covered p univ)
    (P : Finset ℂ) (hp : P.card ≤ 13) :
    ∃ C : Finset ℂ, C.card ≤ 13 ∧ (∀ x ∈ P, ∃ c ∈ C, dist x c < 1) ∧
      (∀ c ∈ C, ∀ d ∈ C, c ≠ d → 2 < dist c d) := by
  obtain ⟨C,hc,hcov,hsep⟩ := finite_strict_of_thirteen h P hp
  exact ⟨C,hc.trans hp,hcov,hsep⟩

theorem closed_of_thirteen (h : ∀ p : Cloud, Function.Injective p → Covered p univ)
    (P : Finset ℂ) (hp : P.card ≤ 13) :
    ∃ C : Finset ℂ, C.card ≤ P.card ∧
      (∀ x ∈ P, ∃ c ∈ C, x ∈ Metric.closedBall c 1) ∧
      (C : Set ℂ).PairwiseDisjoint (fun c => Metric.closedBall c 1) := by
  obtain ⟨C,hc,hcov,hsep⟩ := finite_strict_of_thirteen h P hp
  refine ⟨C,hc,?_,?_⟩
  · intro x hx
    obtain ⟨c,mem,hnear⟩ := hcov x hx
    exact ⟨c,mem,Metric.mem_closedBall.mpr hnear.le⟩
  · intro c h₁ d h₂ hne
    exact Metric.closedBall_disjoint_closedBall (by linarith [hsep c h₁ d h₂ hne])

end Disk13
