import Disk13.Certificate
/-! A short proof of a box bound can name a single nearest translate. -/
noncomputable section
namespace Disk13
open Real Finset
attribute [local irreducible] nearIndices

def Hex (z : ℂ) := |z.re| ≤ 1 ∧ |z.re| + |√3*z.im| ≤ 2

theorem quad_bound (m n : ℤ) : |(m:ℝ)| ≤ (m:ℝ)^2 + m*n + (n:ℝ)^2 := by
  have h (i j : ℤ) : i ≤ i^2+i*j+j^2 := by
    have a : i*(i-1) ≥ 0 := by rcases le_or_gt i 0 with l|l <;> nlinarith
    have b : j*(j+1) ≥ 0 := by rcases le_or_gt 0 j with l|l <;> nlinarith
    have c : (i+j)*(i+j-1) ≥ 0 := by rcases le_or_gt (i+j) 0 with l|l <;> nlinarith
    linarith [sq_nonneg j]
  have b : |m| ≤ m^2+m*n+n^2 := abs_le.mpr ⟨by linarith [h (-m) (-n)],h m n⟩
  exact_mod_cast b

theorem hex_dot_le (z : ℂ) (h : Hex z) (m n : ℤ) :
    |scalar z (lattice m n)| ≤ 2*((m:ℝ)^2 + m*n + (n:ℝ)^2) := by
  let D := (m:ℝ)^2 + m*n + (n:ℝ)^2
  have a : |(m:ℝ)| ≤ D := quad_bound m n
  have b : |(n:ℝ)| ≤ D := by unfold D; linarith [quad_bound n m]
  have c : |(m:ℝ)+n| ≤ D := by
    have q := quad_bound (m+n) (-n)
    push_cast at q
    unfold D
    linarith
  have d : |2*(m:ℝ)+n| + |(n:ℝ)| ≤ 2*D := by
    have a' := abs_le.mp a
    have c' := abs_le.mp c
    rw [←le_sub_iff_add_le,abs_le]
    rcases le_total 0 (n:ℝ) with hn|hn
    · rw [abs_of_nonneg hn]; constructor <;> linarith
    · rw [abs_of_nonpos hn]; constructor <;> linarith
  have s : scalar z (lattice m n) = (2*(m:ℝ)+n)*z.re + (n:ℝ)*(√3*z.im) := by
    norm_num [scalar,lattice]
    ring
  rw [s]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  change _ ≤ 2*D
  linarith only [mul_le_mul_of_nonneg_right d (abs_nonneg z.re),
    mul_le_mul_of_nonneg_left h.2 (abs_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_right b (sub_nonneg.mpr h.1)]

theorem hex_closest (z : ℂ) (h : Hex z) (j : Index) : ‖z‖ ≤ ‖z+lat j‖ := by
  rcases j with ⟨m,n⟩
  have e : ‖z+lattice m n‖^2 = ‖z‖^2 + ‖lattice m n‖^2 + 2*scalar z (lattice m n) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,scalar]
    ring
  unfold lat
  dsimp only
  rw [lat_sq] at e
  nlinarith [(abs_le.mp (hex_dot_le z h m n)).1,norm_nonneg (z+lattice m n)]

theorem one_witness (v e : ℂ) (q d b : ℝ) (k : Index)
    (h : Hex (v+lat k-(q:ℂ)*e)) (hD : q+d+q*b ≤ ‖v+lat k-(q:ℂ)*e‖) :
    ∀ j ∈ nearIndices, q+d+q*b ≤ ‖v+lat j-(q:ℂ)*e‖ := by
  intro j _
  have t := hex_closest _ h (j-k)
  rw [lat_sub,show v+lat k-(q:ℂ)*e+(lat j-lat k) = v+lat j-(q:ℂ)*e by ring] at t
  exact hD.trans t
end Disk13
