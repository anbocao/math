import Disk13.Pack
import Disk13.PriceBin
import Disk13.Trig
import Disk13.Agg
import Disk13.Sweep
/-! Validation of all directions, price bounds and cap bounds on the uniform sector grid. -/
namespace Disk13.Fast
open Real

private theorem ray_dir (p q : ℤ) (θ : ℝ) (hq : 0 < q) (hp : |p| ≤ 2*q)
    (hθ : θ = (p:ℝ)/q * π) :
    ‖unitVec θ - vec (Trig.dir p q S)‖ ≤ 0.0000021 := by
  have h := Trig.dir_bound p q S hq (by norm_num [S]) hp
  have eq : ∀ w : V, vec w = Trig.decode w S := by
    intro w
    simp only [vec, Trig.decode, Trig.vec, Complex.ofReal_div, Complex.ofReal_intCast]
    ring
  rw [hθ,eq]
  exact h.trans (by norm_num [S])

private theorem ray_ceil (q : ℤ) (hq : 36 ≤ q) :
    let b := (3141593+q-1)/q
    (0 ≤ b ∧ b ≤ 100000) ∧ π/(q:ℝ) ≤ (b:ℝ)/S := by
  intro b
  have hq' : 0 < q := by omega
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq'
  have hS : 0 < (S:ℝ) := by norm_num [S]
  refine ⟨⟨Int.ediv_nonneg (by omega) hq'.le,?_⟩,?_⟩
  · apply Int.le_of_lt_add_one
    exact (Int.ediv_lt_iff_lt_mul hq').mpr (by omega)
  · have lower : 3141593 ≤ q*b := by
      have z1 := Int.emod_lt_of_pos (3141593+q-1) hq'
      have z2 := Int.emod_add_mul_ediv (3141593+q-1) q
      unfold b
      omega
    have lowerR : 3141593 ≤ (q:ℝ)*b := by exact_mod_cast lower
    rw [div_le_div_iff₀ hqR hS]
    norm_num only [S,Int.cast_ofNat]
    linarith [pi_lt_d6]

theorem ray_data (N k i : ℕ) (hN : 6 ≤ N) (hk : k < 6) (hi : i < N)
    (t : ℝ) (hθ : t ∈ sector)
    (ht : |t - (-(π/6)+(π/6- -(π/6))*(2*(i:ℝ)+1)/(2*(N:ℝ)))| ≤
      (π/6- -(π/6))/(2*(N:ℝ))) :
    let a := ray N k i
    let t₀ := -(π/6)+(π/6- -(π/6))*(2*(i:ℝ)+1)/(2*(N:ℝ))
    (0 ≤ a.b ∧ a.b ≤ 100000) ∧
    ‖unitVec (t₀-k*(π/3))-vec (a.x,a.y)‖ ≤ 0.0000021 ∧
    |t-t₀| ≤ (a.b:ℝ)/S ∧
    (0 ≤ a.m ∧ a.m ≤ S ∧ (a.m:ℝ)/S ≤ eroded (H t) ∧
      0 ≤ a.p ∧ price t ≤ (a.p:ℝ)/S) := by
  intro a t₀
  let p : ℤ := 2*i+1-(N:ℤ)
  let q : ℤ := 6*N
  let b := (3141593+q-1)/q
  have hq : 36 ≤ q := by unfold q; omega
  have hq' : 0 < q := by omega
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp : |p| ≤ 2*q := by unfold p q; rw [abs_le]; omega
  have hr : |p-2*(k:ℤ)*N| ≤ 2*q := by
    have kg : (k:ℤ)*N ≤ 5*(N:ℤ) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have kn : 0 ≤ (k:ℤ)*N := by positivity
    rw [abs_le,mul_assoc]
    unfold p q
    omega
  have he := ray_dir p q t₀ hq' hp (by
    unfold p q t₀
    push_cast
    field_simp
    ring)
  have hu := ray_dir (p-2*(k:ℤ)*N) q (t₀-k*(π/3)) hq' hr (by
    unfold p q t₀
    push_cast
    field_simp
    ring)
  obtain ⟨hB,hw⟩ := ray_ceil q hq
  have hδ : |t-t₀| ≤ (b:ℝ)/S := by
    apply ht.trans
    convert hw using 1
    unfold q
    push_cast
    field_simp
    ring
  exact ⟨hB,hu,hδ,bin_bounds (Trig.dir p q S).1 (Trig.dir p q S).2 b t t₀ hθ hB he hδ⟩

theorem ray_bound (v : ℂ) (x y d : ℤ) (hb : inside x y = true)
    (hd : 0 ≤ d ∧ d ≤ 2000) (hv : close v x y d) :
    ∀ N : ℕ, 6 ≤ N → ∀ k : ℕ, k < 6 → ∀ i < N, ∀ t ∈ sector,
      |t - (-(π/6)+(π/6- -(π/6))*(2*(i:ℝ)+1)/(2*(N:ℝ)))| ≤ (π/6- -(π/6))/(2*(N:ℝ)) →
      kernel v (k*(π/3),t) ≤ (value (ray N k i) (copies x y) d:ℝ)/(12*S) := by
  intro N hN k hk i hi t hθ ht
  obtain ⟨hB,he,hδ,hl⟩ := ray_data N k i hN hk hi t hθ ht
  exact sweep_bound v x y d t _ k (ray N k i) hb hd hv hθ hB he hδ hl

theorem ray_exclude (v : ℂ) (x y d : ℤ) (hb : inside x y = true)
    (hd : 0 ≤ d ∧ d ≤ 2000) (hv : close v x y d) :
    ∀ N : ℕ, 6 ≤ N → ∀ k : ℕ, k < 6 → ∀ i < N, ∀ t ∈ sector,
      |t - (-(π/6)+(π/6- -(π/6))*(2*(i:ℝ)+1)/(2*(N:ℝ)))| ≤ (π/6- -(π/6))/(2*(N:ℝ)) →
      sweep (ray N k i) (d+1) (copies x y) (ray N k i).m < 0 →
      kernel v (k*(π/3),t) = 0 := by
  intro N hN k hk i hi t hθ ht hit
  obtain ⟨hB,he,hδ,h₁,h₂,_⟩ := ray_data N k i hN hk hi t hθ ht
  exact sweep_exclude v x y d t _ k (ray N k i) hb hd hv hθ hB he hδ ⟨h₁,h₂⟩ hit

end Disk13.Fast
