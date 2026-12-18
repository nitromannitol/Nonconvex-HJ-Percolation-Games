import FiniteRange.Games.TreeTotal
import FiniteRange.Games.MeanComparison

/-! O1: local deterministic block comparison for observed-tree evaluations.
Only terminal values in the reachable Euclidean ball are needed. -/

namespace FiniteRange.Games

noncomputable section

namespace TurnTree

variable {A : Type*} {d : ℕ}

theorem total_block_comparison (tree : TurnTree A) (q : A → Site d) (g : Site d → A → ℝ)
    {D : ℝ} (hD : ∀ a, ‖embed (q a)‖≤D) (n m : ℕ) (x : Site d) (a C : ℝ)
    (h : ∀ y, dist (embed y) (embed x)≤D*n → |tree.total q g m y-a|≤C) :
    |tree.total q g (n+m) x-tree.total q g n x-a|≤C := by
  induction n generalizing x with
  | zero => simpa [total] using h x (by simp)
  | succ n ih =>
    have hsub (l : A) (y : Site d) (hy : dist (embed y) (embed (x+q l))≤D*n) :
        dist (embed y) (embed x)≤D*(n+1:ℕ) := by
      have hmove : dist (embed (x+q l)) (embed x)≤D := by
        rw [embed_add,dist_eq_norm,add_sub_cancel_left]
        exact hD l
      have ht := dist_triangle (embed y) (embed (x+q l)) (embed x)
      push_cast
      linarith only [hy,hmove,ht]
    let F := fun l => g x l+tree.total q g (n+m) (x+q l)
    let G := fun l => g x l+tree.total q g n (x+q l)
    have htail (l : A) := ih (x+q l) (fun y hy => h y (hsub l y hy))
    have hlow := tree.value_mono (f := fun l => G l+(a-C)) (g := F) (fun l => by
      dsimp [F,G]
      linarith only [(abs_le.mp (htail l)).1])
    have hhigh := tree.value_mono (f := F) (g := fun l => G l+(a+C)) (fun l => by
      dsimp [F,G]
      linarith only [(abs_le.mp (htail l)).2])
    rw [tree.value_add_const] at hlow hhigh
    rw [Nat.succ_add]
    change |tree.value F-tree.value G-a|≤C
    exact abs_le.mpr ⟨by linarith only [hlow],by linarith only [hhigh]⟩

end TurnTree
end
end FiniteRange.Games
