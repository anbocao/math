import Disk13.Tiles
import Disk13.Paired
/-! The soundness of a finite certificate, distinct from the standalone
C++ checks. No certificate for the three ranges is assumed as an axiom. -/
noncomputable section
namespace Disk13
open Real Finset MeasureTheory

theorem row_sound {l r a b u x y : ℝ} (hl : 0 ≤ l) (hr : r ≤ 48)
    (hx : x ∈ Set.Icc l r) (hy : y ∈ Set.Icc a b) (h : RowProof l r a b u) :
    integralRow (x:ℂ) y ≤ u := by
  obtain ⟨c,tiles,cu⟩ := h
  have hh : -(π/6) ≤ π/6 := by linarith [pi_pos]
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hh).mpr (row_integrable (x:ℂ) y)
  unfold integralRow sector
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hh]
  apply le_trans _ cu
  apply tiles_sound tiles _ hh hi
  rintro s t price' ss _ tt ⟨v,e,d,w,hv,he,cert⟩ θ hθ
  have sect : θ ∈ sector := ⟨ss.trans hθ.1,hθ.2.trans tt⟩
  apply box_sound x y θ (hl.trans hx.1) (hx.2.trans hr) sect v e d w price' _ _ cert
  · apply (norm_sub_le_norm_sub_add_norm_sub _ (midPoint l r a b) _).trans
    exact (add_le_add_right (outer_error hl hx hy) _).trans hv
  · apply (norm_sub_le_norm_sub_add_norm_sub _ (unitVec (centre s t)) _).trans
    exact (add_le_add_right ((chord_le _ _).trans (centre_error hθ)) _).trans he

theorem slab_sound {l r U x : ℝ} (hl : 0 ≤ l) (hr : r ≤ 48)
    (hx : x ∈ Set.Icc l r) (h : Slab l r U) : avg (kernel (x:ℂ)) ≤ U := by
  obtain ⟨c,tiles,cu⟩ := h
  have hh : (0:ℝ) ≤ 2*π := by positivity
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).mpr (rows_integrable (x:ℂ))
  rw [avg_as_rows,turnRange,←intervalIntegral.integral_of_le hh]
  apply le_trans _ cu
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact tiles_sound tiles _ hh hi fun _ _ _ _ _ _ cert _ hy => row_sound hl hr hx hy cert

inductive RangeProof (U : ℝ) : ℝ → ℝ → Prop
  | single {a b : ℝ} (h : Slab a b U) : RangeProof U a b
  | join {a m b : ℝ} (ha : a ≤ m) (hb : m ≤ b)
      (left : RangeProof U a m) (right : RangeProof U m b) : RangeProof U a b

theorem range_sound {l r U x : ℝ} (h : RangeProof U l r)
    (hl : 0 ≤ l) (hr : r ≤ 48) (hx : x ∈ Set.Icc l r) : avg (kernel (x:ℂ)) ≤ U := by
  induction h with
  | single cert => exact slab_sound hl hr hx cert
  | @join a m b ha hb _ _ ihl ihr =>
    rcases le_total x m with hm|hm
    · exact ihl hl (hb.trans hr) ⟨hx.1,hm⟩
    · exact ihr (hl.trans ha) hr ⟨hm,hx.2⟩

/-- This proposition has not been discharged. The angular and radial domains
are all closed here. A stronger bound is requested at both shared endpoints. -/
def Certificate : Prop :=
  RangeProof 0.0024 0.006 1.94 ∧
  RangeProof 0.0034 1.94 2.06 ∧
  RangeProof 0.0024 2.06 48

theorem core_of_certificate (h : Certificate) : CoreEstimate := by
  intro r hl hu
  constructor
  · intro b
    exact range_sound h.2.1 (by norm_num) (by norm_num) b
  · intro b
    rcases le_total r 1.94 with lo|lo
    · exact range_sound h.1 (by norm_num) (by norm_num) ⟨hl,lo⟩
    · have hi : 2.06 ≤ r := le_of_not_ge (fun z => b ⟨lo,z⟩)
      exact range_sound h.2.2 (by norm_num) (by norm_num) ⟨hi,hu⟩

theorem thirteen_from_certificate (h : Certificate) (p : Cloud) (hp : Function.Injective p) :
    Covered p univ := thirteen_from_core (core_of_certificate h) p hp
end Disk13
