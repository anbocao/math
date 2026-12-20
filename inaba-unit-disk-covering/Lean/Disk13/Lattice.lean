import Disk13.Rays
noncomputable section
namespace Disk13
open Finset Real Filter Topology

theorem lattice_gap (m n : ℤ) : lattice m n = 0 ∨ 2 ≤ ‖lattice m n‖ := by
  by_cases h : m = 0 ∧ n = 0
  · simp [lattice,h.1,h.2]
  right
  have e : ‖lattice m n‖^2 = 4*((m:ℝ)^2 + m*n + (n:ℝ)^2) := by
    norm_num [lattice,Complex.sq_norm,Complex.normSq_apply]
    linarith only [congrArg (fun x : ℝ => (n:ℝ)^2*x) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
  have pos : 0 < m^2 + m*n + n^2 := by
    have h1 : 0 < m^2 + n^2 := by
      by_cases a : m=0
      · have b : n ≠ 0 := fun z => h ⟨a,z⟩
        nlinarith [sq_pos_of_ne_zero b]
      · nlinarith [sq_pos_of_ne_zero a]
    nlinarith [sq_nonneg (m+n)]
  have k : (1:ℝ) ≤ (m:ℝ)^2 + m*n + (n:ℝ)^2 := by
    exact_mod_cast (show 1 ≤ m^2+m*n+n^2 by omega)
  nlinarith [norm_nonneg (lattice m n)]

theorem lattice_sep (k l : ℤ × ℤ) :
    lattice k.1 k.2 = lattice l.1 l.2 ∨ 2 ≤ ‖lattice l.1 l.2 - lattice k.1 k.2‖ := by
  have e : lattice (l.1-k.1) (l.2-k.2) = lattice l.1 l.2 - lattice k.1 k.2 := by
    unfold lattice
    push_cast
    ring
  have h := lattice_gap (l.1-k.1) (l.2-k.2)
  rwa [e,sub_eq_zero,eq_comm (a:=lattice l.1 l.2)] at h

/-- A single successful rotation and translation gives a Euclidean cover. -/
theorem from_shift (p : Cloud) (s : Finset Idx) (a : ℝ) (y : ℂ)
    (hit : ∀ j ∈ s, ∃ k : ℤ × ℤ, ‖unitVec a * p j + lattice k.1 k.2 - y‖ < 1) :
    Covered p s := by
  have ha : unitVec a ≠ 0 := norm_ne_zero_iff.mp (by rw [unit_norm]; norm_num)
  have pick (j : Idx) : ∃ k : ℤ × ℤ, j ∈ s →
      ‖unitVec a * p j + lattice k.1 k.2 - y‖ < 1 := by
    by_cases h : j ∈ s
    · obtain ⟨k,hk⟩ := hit j h
      exact ⟨k,fun _ => hk⟩
    · exact ⟨(0,0),fun he => (h he).elim⟩
  choose k hk using pick
  let w := fun j => lattice (k j).1 (k j).2
  let c := fun j => (y-w j)/unitVec a
  have norm (x : ℂ) : ‖x‖ = ‖unitVec a * x‖ := by rw [norm_mul,unit_norm,one_mul]
  have e (j : Idx) : unitVec a * c j = y-w j := by unfold c; field_simp
  refine ⟨c,?_,?_⟩
  · intro j hj
    rw [dist_eq_norm_sub,norm,mul_sub,e]
    rw [show unitVec a*p j - (y-w j) = unitVec a*p j + w j-y by ring]
    exact hk j hj
  intro i _ j _
  rcases lattice_sep (k i) (k j) with he | hs
  · left
    change w i = w j at he
    simp [c,he]
  · right
    rw [dist_eq_norm_sub,norm,mul_sub,e,e,show y-w i-(y-w j)=w j-w i by ring]
    exact hs

/-- An uncovered configuration has another site whose bisector radius is
at least 1, in every direction. Move the test shift slightly inward. -/
theorem witness (p : Cloud) (s : Finset Idx) (fail : ¬Covered p s)
    (i : Idx) (z : Ang) :
    ∃ j ∈ s.erase i, 1 ≤ radius (p j-p i) z := by
  let a := unitVec z.1
  let e := unitVec z.2
  let w := fun j (k : ℤ × ℤ) => a*(p j-p i) + lattice k.1 k.2
  have he : ‖e‖ = 1 := unit_norm _
  have find : ∃ j ∈ s.erase i, ∀ k : ℤ × ℤ, 1 ≤ ‖w j k-e‖ := by
    by_contra! nope
    have good : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), ∀ j ∈ s.erase i,
        ∃ k : ℤ × ℤ, ‖w j k-(t:ℂ)*e‖ < 1 := by
      apply (eventually_all_finset _).mpr
      intro j hj
      obtain ⟨k,hk⟩ := nope j hj
      have cont : Continuous (fun t : ℝ => ‖w j k-(t:ℂ)*e‖) := by fun_prop
      have hi' := cont.continuousAt.eventually_lt (g:=fun _ => (1:ℝ))
        (x₀:=1) continuousAt_const (by simpa using hk)
      exact (hi'.filter_mono nhdsWithin_le_nhds).mono fun _ ht => ⟨k,ht⟩
    have pos : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), 0 < t :=
      (lt_mem_nhds (show (0:ℝ) < 1 by norm_num) : Set.Ioi (0:ℝ) ∈ 𝓝 (1:ℝ)) |>
        fun h => nhdsWithin_le_nhds h
    have lt : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), t < 1 := self_mem_nhdsWithin
    obtain ⟨t,ht,hp,hl⟩ := (good.and (pos.and lt)).exists
    apply fail
    apply from_shift p s z.1 (a*p i + (t:ℂ)*e)
    intro j hj
    by_cases h : j=i
    · subst j
      refine ⟨(0,0),?_⟩
      simp [lattice,a,he,abs_of_pos hp,hl]
    · obtain ⟨k,hk⟩ := ht j (mem_erase.mpr ⟨h,hj⟩)
      refine ⟨k,?_⟩
      rw [show unitVec z.1*p j+lattice k.1 k.2-(a*p i+(t:ℂ)*e) = w j k-(t:ℂ)*e by
        unfold w a; ring]
      exact hk
  obtain ⟨j,hj,h⟩ := find
  refine ⟨j,hj,le_ciInf fun k => ?_⟩
  change 1 ≤ copyRadius e (w j k)
  unfold copyRadius
  split
  · rename_i hd
    refine le_min (by norm_num) ((le_div_iff₀ (by positivity)).mpr ?_)
    have expand := norm_difference (w j k) e he 1
    simp only [Complex.ofReal_one,one_mul] at expand
    nlinarith [h k]
  · norm_num
end Disk13
