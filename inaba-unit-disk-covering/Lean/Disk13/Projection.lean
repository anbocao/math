import Disk13.Polar
noncomputable section
namespace Disk13
open MeasureTheory Real
open scoped ENNReal

abbrev Index := ℤ × ℤ
def lat (k : Index) := lattice k.1 k.2
def rect := Set.Ioc (0:ℝ) 2 ×ˢ Set.Ioc (0:ℝ) (√3)
def boxC := Complex.measurableEquivRealProd ⁻¹' rect

theorem meas_rect : MeasurableSet rect := measurableSet_Ioc.prod measurableSet_Ioc
theorem meas_box : MeasurableSet boxC := Complex.measurableEquivRealProd.measurable meas_rect
theorem box_finite : volume boxC ≠ ⊤ := by
  rw [boxC,Complex.volume_preserving_equiv_real_prod.measure_preimage meas_rect.nullMeasurableSet]
  exact ne_of_lt (lt_of_le_of_lt (measure_mono (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
    (IsCompact.measure_lt_top (isCompact_Icc.prod isCompact_Icc)))

theorem coordinate_unique (a h : ℝ) (m n : ℤ) (ph : 0 < h)
    (hm : a + m*h ∈ Set.Ioc 0 h) (hn : a + n*h ∈ Set.Ioc 0 h) : m = n := by
  by_contra he
  rcases lt_or_gt_of_ne he with e | e
  · have h' : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
    linarith [mul_le_mul_of_nonneg_right h' ph.le,hm.1,hn.2]
  · have h' : (n:ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
    linarith [mul_le_mul_of_nonneg_right h' ph.le,hn.1,hm.2]

theorem representative_unique (z : ℂ) (k l : Index)
    (hk : z + lat k ∈ boxC) (hl : z + lat l ∈ boxC) : k=l := by
  rcases k with ⟨m,n⟩
  rcases l with ⟨a,b⟩
  change (z + lattice m n).re ∈ Set.Ioc 0 2 ∧ (z + lattice m n).im ∈ Set.Ioc 0 (√3) at hk
  change (z + lattice a b).re ∈ Set.Ioc 0 2 ∧ (z + lattice a b).im ∈ Set.Ioc 0 (√3) at hl
  norm_num [lattice] at hk hl
  have en : n = b := coordinate_unique z.im (√3) n b (by positivity) hk.2 hl.2
  subst b
  have em : m = a := by
    apply coordinate_unique (z.re+n) 2 m a (by norm_num)
    · rw [show z.re+n+(m:ℝ)*2=z.re+(2*m+n) by ring]; exact hk.1
    · rw [show z.re+n+(a:ℝ)*2=z.re+(2*a+n) by ring]; exact hl.1
  rw [em]

/-- Projection into a period rectangle by all lattice translates. -/
def project (b : ℂ) (S : Set ℂ) :=
    ⋃ k : Index, {x | x ∈ boxC ∧ x - (b+lat k) ∈ S}

theorem project_sub (b : ℂ) (S : Set ℂ) : project b S ⊆ boxC := by
  intro x hx
  obtain ⟨k,h⟩ := Set.mem_iUnion.mp hx
  exact h.1

theorem project_area (b : ℂ) (S : Set ℂ) (ms : MeasurableSet S) :
    volume (project b S) ≤ volume S := by
  let A := fun k : Index => {x : ℂ | x ∈ boxC ∧ x-(b+lat k) ∈ S}
  let B := fun k : Index => {z : ℂ | z+(b+lat k) ∈ boxC ∧ z ∈ S}
  have me (k : Index) : MeasurableSet (B k) :=
    ((measurable_id.add_const (b+lat k)) meas_box).inter ms
  have eq (k : Index) : volume (A k) = volume (B k) := by
    rw [←measure_preimage_add_right volume (b+lat k) (A k)]
    simp [A,B,Set.preimage]
  have dj : Pairwise (Function.onFun Disjoint B) := by
    intro k l h
    refine Set.disjoint_left.mpr fun z hk hl => h (representative_unique (z+b) k l ?_ ?_)
    · rw [add_assoc]; exact hk.1
    · rw [add_assoc]; exact hl.1
  calc
    volume (project b S) ≤ ∑' k, volume (A k) := measure_iUnion_le _
    _ = ∑' k, volume (B k) := tsum_congr eq
    _ = volume (⋃ k, B k) := (measure_iUnion dj me).symm
    _ ≤ volume S := measure_mono (Set.iUnion_subset fun _ _ hz => hz.2)

def rotate (a : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  rotation ⟨unitVec a, by simp [Submonoid.unitSphere,unit_norm]⟩
theorem rotate_mul (a : ℝ) (x : ℂ) : rotate a x = unitVec a * x := rfl

theorem project_rotated (b : ℂ) (a : ℝ) (g : ℝ → ℝ) (mg : Measurable g) :
    volume.real (project b (rotate a ⁻¹' patch g)) ≤ volume.real (patch g) := by
  have mp := patch_meas mg
  rw [measureReal_def,measureReal_def]
  apply ENNReal.toReal_mono (patch_finite g)
  exact (project_area b _ ((rotate a).continuous.measurable mp)).trans
    ((rotate a).measurePreserving.measure_preimage mp.nullMeasurableSet).le
end Disk13
