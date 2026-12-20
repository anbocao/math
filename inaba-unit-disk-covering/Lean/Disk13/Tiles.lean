import Disk13.BoxSound
/-! Soundness of interval bisection trees. Distinct children may use
different meshes. Costs are signed, so the lengths matter. -/
noncomputable section
namespace Disk13
open Real MeasureTheory

inductive Tiles (check : ℝ → ℝ → ℝ → Prop) : ℝ → ℝ → ℝ → Prop
  | single {a b u : ℝ} (h : check a b u) : Tiles check a b ((b-a)*u)
  | join {a m b l r : ℝ} (ha : a ≤ m) (hb : m ≤ b)
      (left : Tiles check a m l) (right : Tiles check m b r) : Tiles check a b (l+r)

theorem tiles_sound {check : ℝ → ℝ → ℝ → Prop} {a b s : ℝ} (h : Tiles check a b s)
    (f : ℝ → ℝ) (hab : a ≤ b) (hi : IntervalIntegrable f volume a b)
    (ok : ∀ l r u, a ≤ l → l ≤ r → r ≤ b → check l r u →
        ∀ x ∈ Set.Icc l r, f x ≤ u) :
    (∫ x in a..b, f x) ≤ s := by
  induction h with
  | @single a b u h =>
    have m := intervalIntegral.integral_mono_on hab hi
      (intervalIntegrable_const (c:=u)) (ok a b u le_rfl hab le_rfl h)
    rwa [intervalIntegral.integral_const,smul_eq_mul] at m
  | @join a m b l r ha hb _ _ ihl ihr =>
    have hl : IntervalIntegrable f volume a m := hi.mono_set (by
      rw [Set.uIcc_of_le ha,Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc le_rfl hb)
    have hr : IntervalIntegrable f volume m b := hi.mono_set (by
      rw [Set.uIcc_of_le hb,Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc ha le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals hl hr]
    exact add_le_add (ihl ha hl fun i j u ai ij jm => ok i j u ai ij (jm.trans hb))
      (ihr hb hr fun i j u mi ij jb => ok i j u (ha.trans mi) ij jb)

def centre (l r : ℝ) := (l+r)/2
def halfWidth (l r : ℝ) := (r-l)/2

theorem centre_error {l r x : ℝ} (hx : x ∈ Set.Icc l r) :
    |x-centre l r| ≤ halfWidth l r := by
  unfold centre halfWidth
  exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

def midPoint (l r a b : ℝ) := unitVec (centre a b) * (centre l r : ℂ)

def outerError (l r a b : ℝ) := halfWidth l r + r*halfWidth a b

theorem outer_error {l r a b x y : ℝ} (hl : 0 ≤ l)
    (hx : x ∈ Set.Icc l r) (hy : y ∈ Set.Icc a b) :
    ‖unitVec y*(x:ℂ)-midPoint l r a b‖ ≤ outerError l r a b := by
  have hx0 := hl.trans hx.1
  have z : unitVec y*(x:ℂ)-midPoint l r a b =
      unitVec (centre a b)*((x:ℂ)-(centre l r:ℂ))+
        (x:ℂ)*(unitVec y-unitVec (centre a b)) := by unfold midPoint; ring
  rw [z]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,unit_norm,one_mul,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx0]
  exact add_le_add (centre_error hx) (mul_le_mul hx.2
    ((chord_le _ _).trans (centre_error hy)) (norm_nonneg _) (hx0.trans hx.2))

/-- A leaf may round either nominal vector if it accounts for the error. -/
def Leaf (l r a b s t u : ℝ) : Prop :=
  ∃ (v e : ℂ) (d w : ℝ),
    outerError l r a b + ‖midPoint l r a b-v‖ ≤ d ∧
    halfWidth s t + ‖unitVec (centre s t)-e‖ ≤ w ∧ BoxProof v e d w u

def RowProof (l r a b u : ℝ) : Prop :=
  ∃ c, Tiles (Leaf l r a b) (-(π/6)) (π/6) c ∧ c ≤ u

def Slab (l r U : ℝ) : Prop :=
  ∃ c, Tiles (RowProof l r) 0 (2*π) c ∧ (3/π)*c ≤ U
end Disk13
