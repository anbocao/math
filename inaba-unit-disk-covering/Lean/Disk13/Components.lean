import Disk13.Geometry
noncomputable section
namespace Disk13
open Finset

/-- Each input uses one center. Repetitions represent points in the same disk. -/
def Covered (p : Cloud) (s : Finset Idx) : Prop :=
  ∃ c : Cloud, (∀ i ∈ s, dist (p i) (c i) < 1) ∧
    ∀ i ∈ s, ∀ j ∈ s, c i = c j ∨ 2 ≤ dist (c i) (c j)

def Small (p : Cloud) (s : Finset Idx) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, dist (p i) (p j) ≤ 48

theorem combine (p : Cloud) {s t : Finset Idx}
    (ht : Covered p t) (hu : Covered p (s \ t))
    (sep : ∀ i ∈ t, ∀ j ∈ s \ t, 4 ≤ dist (p i) (p j)) : Covered p s := by
  obtain ⟨a,ha,ga⟩ := ht
  obtain ⟨b,hb,gb⟩ := hu
  have gap (i) (hi : i ∈ t) (j) (hj : j ∈ s \ t) : 2 ≤ dist (a i) (b j) := by
    have e := hb j hj
    rw [dist_comm] at e
    linarith [ha i hi,sep i hi j hj,dist_triangle (p i) (a i) (p j),
      dist_triangle (a i) (b j) (p j)]
  refine ⟨fun i => if i ∈ t then a i else b i, ?_, ?_⟩
  · intro i hi
    by_cases h : i ∈ t
    · simpa [h] using ha i h
    · simpa [h] using hb i (mem_sdiff.mpr ⟨hi,h⟩)
  intro i hi j hj
  by_cases h : i ∈ t <;> by_cases g : j ∈ t <;> simp only [h,g,if_true,if_false]
  · exact ga i h j g
  · exact Or.inr (gap i h j (mem_sdiff.mpr ⟨hj,g⟩))
  · right
    rw [dist_comm]
    exact gap j g i (mem_sdiff.mpr ⟨hi,h⟩)
  · exact gb i (mem_sdiff.mpr ⟨hi,h⟩) j (mem_sdiff.mpr ⟨hj,g⟩)

theorem reduce_diameter (p : Cloud) (local_cover : ∀ s, Small p s → Covered p s) :
    Covered p univ := by
  classical
  by_contra bad
  let failures := univ.powerset.filter (fun s : Finset Idx => ¬Covered p s)
  have ne : failures.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_powerset.mpr (subset_refl _),bad⟩⟩
  obtain ⟨s,mem,least⟩ := exists_min_image failures Finset.card ne
  have fail : ¬Covered p s := (mem_filter.mp mem).2
  have smaller (t : Finset Idx) (ht : t.card < s.card) : Covered p t := by
    by_contra no
    exact (not_le.mpr ht) (least t (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),no⟩))
  have grow (t : Finset Idx) (sub : t ⊆ s) (pos : 0 < t.card) (lt : t.card < s.card) :
      ∃ i ∈ t, ∃ j ∈ s \ t, dist (p i) (p j) < 4 := by
    by_contra! apart
    apply fail
    apply combine p (smaller t lt) (smaller (s \ t) ?_) apart
    rw [card_sdiff_of_subset sub]
    omega
  apply fail
  apply local_cover
  intro a ha b hb
  have bound (k : ℕ) (hk : k < s.card) :
      ∃ t ⊆ s, t.card = k+1 ∧ ∀ j ∈ t, dist (p a) (p j) ≤ 4*(k:ℝ) := by
    induction k with
    | zero => exact ⟨{a},singleton_subset_iff.mpr ha,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨t,sub,ct,ok⟩ := ih (by omega)
      obtain ⟨i,hi,j,hj,d⟩ := grow t sub (by omega) (by omega)
      obtain ⟨js,jt⟩ := mem_sdiff.mp hj
      refine ⟨insert j t,insert_subset js sub,by rw [card_insert_of_notMem jt,ct],?_⟩
      intro u hu
      push_cast
      rcases mem_insert.mp hu with rfl | old
      · linarith [ok i hi,dist_triangle (p a) (p i) (p u)]
      · linarith [ok u old]
  have hn := card_pos.mpr (show s.Nonempty from ⟨a,ha⟩)
  obtain ⟨t,sub,ct,ok⟩ := bound (s.card-1) (by omega)
  have eq : t = s := eq_of_subset_of_card_le sub (by omega)
  subst t
  have lim : s.card ≤ 13 := by simpa [Idx] using card_le_univ s
  have lim' : ((s.card-1:ℕ):ℝ) ≤ 12 := by exact_mod_cast (show s.card-1 ≤ 12 by omega)
  linarith [ok b hb]
end Disk13
