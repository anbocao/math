import Disk13.Agg
namespace Disk13.Fast

theorem pmemo_spec {α : Type} [Inhabited α] (n : ℕ) (f : ℕ → α) (i : ℕ) (hi : i < n) :
    (pmemo n f)[i]! = f i := by
  unfold pmemo
  rw [memo_spec _ _ i hi, memo_spec _ _ i hi]
  rfl

theorem pAll_spec (n : ℕ) (f : ℕ → Bool) :
    pAll n f = true ↔ ∀ i < n, f i = true := by
  unfold pAll
  rw [allN_spec]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [pmemo_spec _ _ i hi]
end Disk13.Fast
