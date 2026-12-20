import Disk13.Pack
/-! The finite list includes every lattice copy which might matter for a
disk in the hexagon. Its integer positions enclose the true positions. -/
namespace Disk13.Fast
open Real

private theorem index_box (j : Index) :
    j ∈ indices ↔ (-2 ≤ j.1 ∧ j.1 ≤ 2 ∧ -1 ≤ j.2 ∧ j.2 ≤ 1) := by
  simp only [indices,List.mem_flatMap,List.mem_map,List.mem_cons,List.not_mem_nil]
  constructor
  · rintro ⟨b,hb,a,ha,rfl⟩
    rcases hb with rfl|rfl|rfl|h
    all_goals rcases ha with rfl|rfl|rfl|rfl|rfl|h'
    all_goals first | contradiction | norm_num
  · intro h
    exact ⟨j.2,by omega,j.1,by omega,rfl⟩

private theorem retained_copy (x y : ℤ) (w : Copy) :
    w ∈ copies x y ↔ (∃ j ∈ indices, candidate x y j = w) ∧ w.n ≤ 2320000*2320000 := by
  simp only [copies,List.mem_mergeSort,List.mem_filter,List.mem_map,decide_eq_true_eq]

private theorem nominal_size (x y : ℤ) :
    ‖vec (x,y)‖ ≤ 2.32 ↔ x*x+y*y ≤ 2320000*2320000 := by
  have e : ‖vec (x,y)‖^2 = ((x:ℝ)*x+y*y)/1000000000000 := by
    norm_num [vec,S,Complex.sq_norm,Complex.normSq_apply]; ring
  have eq : ((x:ℝ)*x+y*y ≤ 2320000*2320000) ↔ x*x+y*y ≤ 2320000*2320000 := by
    norm_cast
  rw [←eq]
  constructor <;> intro h <;> nlinarith [norm_nonneg (vec (x,y))]

private theorem candidate_close (v : ℂ) (x y d : ℤ) (hv : close v x y d)
    (j : Index) (hj : j ∈ indices) :
    close (v+lat j) (candidate x y j).x (candidate x y j).y (d+1) := by
  have h := (index_box j).mp hj
  have a : |(j.2:ℝ)| ≤ 1 := by
    exact_mod_cast (abs_le.mpr ⟨h.2.2.1,h.2.2.2⟩)
  have b : |√3-1.732051| ≤ (0.000001:ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have eq : vec (x,y)+lat j - vec ((candidate x y j).x,(candidate x y j).y) =
      ((((j.2:ℝ))*(√3-1.732051):ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> norm_num [vec,lat,lattice,candidate,S] <;> ring
  unfold close at hv ⊢
  apply (norm_sub_le_norm_sub_add_norm_sub _ (vec (x,y)+lat j) _).trans
  rw [add_sub_add_right_eq_sub,eq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,Int.cast_add,Int.cast_one]
  apply (add_le_add hv (mul_le_mul a b (abs_nonneg _) (by norm_num))).trans
  norm_num [S]; linarith

private theorem short_index (v : ℂ) (x y d : ℤ) (hb : inside x y = true)
    (hd : 0 ≤ d ∧ d ≤ 2000) (hv : close v x y d) (j : Index)
    (small : ‖v+lat j‖ < 2.31) : j ∈ indices := by
  simp only [inside, ← abs_eq_max_neg] at hb
  have h := of_decide_eq_true hb
  have xg : |(x:ℝ)| ≤ 1001000 := by exact_mod_cast h.1
  have yg : |(y:ℝ)| ≤ 868000 := by exact_mod_cast h.2
  have d' : (d:ℝ) ≤ 2000 := by exact_mod_cast hd.2
  have xi := abs_le.mp xg
  have yi := abs_le.mp yg
  have tr := norm_sub_le_norm_sub_add_norm_sub (vec (x,y)) v (-lat j)
  rw [norm_sub_rev (vec (x,y)) v,sub_neg_eq_add,sub_neg_eq_add] at tr
  unfold close at hv
  norm_num [S] at hv
  have sm : ‖vec (x,y) + lat j‖ ≤ 2.312 := by linarith
  have re := abs_le.mp ((Complex.abs_re_le_norm _).trans sm)
  have im := abs_le.mp ((Complex.abs_im_le_norm _).trans sm)
  norm_num [vec,S,lat,lattice] at re im
  have gt : 1.7 ≤ √3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have j2 : -1 ≤ j.2 ∧ j.2 ≤ 1 := by
    constructor
    · by_contra! b
      have e : (2:ℝ) ≤ -(j.2:ℝ) := by exact_mod_cast (show (2:ℤ) ≤ -j.2 by omega)
      have f := mul_le_mul e gt (by norm_num) (by linarith)
      linarith [im.1,yi.2]
    · by_contra! b
      have e : (2:ℝ) ≤ (j.2:ℝ) := by exact_mod_cast (show (2:ℤ) ≤ j.2 by omega)
      have f := mul_le_mul e gt (by norm_num) (by linarith)
      linarith [im.2,yi.1]
  have bounds : -(3:ℝ) < j.1 ∧ (j.1:ℝ) < 3 := by
    have jj : -(1:ℝ) ≤ (j.2:ℝ) ∧ (j.2:ℝ) ≤ 1 := by exact_mod_cast j2
    constructor <;> linarith [jj.1,jj.2,xi.1,xi.2,re.1,re.2]
  have b : -3 < j.1 ∧ j.1 < 3 := by exact_mod_cast bounds
  exact (index_box j).mpr ⟨by omega,by omega,j2⟩

/-- Every retained lattice copy has a valid error bound. Any copy omitted
from the finite list is far from the origin. -/
theorem pack_valid (v : ℂ) (x y d : ℤ) (hb : inside x y = true)
    (hd : 0 ≤ d ∧ d ≤ 2000) (hv : close v x y d) :
    (∀ w ∈ copies x y, w.n = w.x*w.x + w.y*w.y ∧ ‖vec (w.x,w.y)‖ ≤ 2.32 ∧
      ∃ j : Index, close (v+lat j) w.x w.y (d+1)) ∧
    (∀ j : Index, 2.31 ≤ ‖v+lat j‖ ∨ ∃ w ∈ copies x y, close (v+lat j) w.x w.y (d+1)) := by
  constructor
  · intro w hw
    obtain ⟨⟨j,hj,rfl⟩,hn⟩ := (retained_copy x y w).mp hw
    exact ⟨rfl,(nominal_size _ _).mpr hn,j,candidate_close v x y d hv j hj⟩
  · intro j
    rcases le_or_gt 2.31 ‖v+lat j‖ with h|h
    · exact Or.inl h
    right
    have hj := short_index v x y d hb hd hv j h
    have hi := candidate_close v x y d hv j hj
    refine ⟨candidate x y j,(retained_copy _ _ _).mpr ⟨⟨j,hj,rfl⟩,?_⟩,hi⟩
    apply (nominal_size (candidate x y j).x (candidate x y j).y).mp
    have r := norm_sub_norm_le (vec ((candidate x y j).x,(candidate x y j).y)) (v+lat j)
    rw [norm_sub_rev] at r
    unfold close at hi
    norm_num [S] at hi
    have dd : (d:ℝ) ≤ 2000 := by exact_mod_cast hd.2
    linarith

end Disk13.Fast
