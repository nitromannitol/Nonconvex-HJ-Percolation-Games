import FiniteRange.Games.DiscountPolicy
import Mathlib.Topology.MetricSpace.Basic

/-! L7: a single time-dependent observed-history policy follows the
one-turn optimal decision for a time-indexed continuation function.
A local Bellman inequality yields a finite-prefix guarantee with the
sum of its deterministic errors, for every opposing policy. -/

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

def timedMax (F : ℕ → X → ℝ) (t : ℕ) (x : X) : MaxPolicy I J :=
  ⟨fun h => argmax (fun i => finiteMin (fun j => G.reward (G.historySite x h) i j+
      F (t+h.length+1) (G.next (G.historySite x h) i j))),
   fun h j => argmax (fun i => G.reward (G.historySite x h) i j+
      F (t+h.length+1) (G.next (G.historySite x h) i j))⟩

def timedMin (F : ℕ → X → ℝ) (t : ℕ) (x : X) : MinPolicy I J :=
  ⟨fun h => argmin (fun j => finiteMax (fun i => G.reward (G.historySite x h) i j+
      F (t+h.length+1) (G.next (G.historySite x h) i j))),
   fun h i => argmin (fun j => G.reward (G.historySite x h) i j+
      F (t+h.length+1) (G.next (G.historySite x h) i j))⟩

theorem timedMax_after (F : ℕ → X → ℝ) (t : ℕ) (x : X) (r : Bool) (i : I) (j : J) :
    (G.timedMax F t x).after (r,i,j)=G.timedMax F (t+1) (G.next x i j) := by
  have he (h : History I J) : t+((r,i,j)::h).length+1=t+1+h.length+1 := by simp; omega
  simp only [MaxPolicy.after,timedMax,historySite,List.foldl_cons,he]

theorem timedMin_after (F : ℕ → X → ℝ) (t : ℕ) (x : X) (r : Bool) (i : I) (j : J) :
    (G.timedMin F t x).after (r,i,j)=G.timedMin F (t+1) (G.next x i j) := by
  have he (h : History I J) : t+((r,i,j)::h).length+1=t+1+h.length+1 := by simp; omega
  simp only [MinPolicy.after,timedMin,historySite,List.foldl_cons,he]

variable [PseudoMetricSpace X]

theorem timedMax_guarantee (rule : Rule) (F : ℕ → X → ℝ) (err : ℕ → ℝ) (h : ℝ)
    (origin : X) {D : ℝ} (hD : ∀ x i j, dist (G.next x i j) x≤D)
    (hstep : ∀ (t : ℕ) (x : X), dist x origin≤D*t → h+F t x-err t≤G.T rule (F (t+1)) x)
    (n t : ℕ) (x : X) (hx : dist x origin≤D*t) (E : ℝ)
    (hE : ∀ y, dist y origin≤D*((t+n:ℕ):ℝ) → F (t+n) y≤E) (op : MinPolicy I J) :
    h*n+F t x-E-(∑ k∈Finset.range n, err (t+k))≤G.policyPayoff rule 1 1 n (G.timedMax F t x) op x := by
  induction n generalizing t x op with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_add,Finset.range_zero,Finset.sum_empty,sub_zero,policyPayoff]
    have hh := hE x (by simpa using hx)
    simpa using sub_nonpos.mpr hh
  | succ n ih =>
    let pay := fun i j => G.reward x i j+F (t+1) (G.next x i j)
    let i₁ := argmax (fun i => finiteMin (pay i))
    let i₂ := argmax (fun i => pay i (op.first []))
    have h₁ : maxFirstValue pay≤pay i₁ (op.answer [] i₁) := finiteMin_le _ _
    have h₂ : minFirstValue pay≤pay i₂ (op.first []) := finiteMin_le _ _
    have hh := hstep t x hx
    simp only [Game.T,Game.bellman,one_mul] at hh
    change h+F t x-err t≤matrixValue rule pay at hh
    have hbranch (r : Bool) (i : I) (j : J) :
      pay i j+h*n-E-(∑ k∈Finset.range n, err (t+1+k))≤
        G.reward x i j+G.policyPayoff rule 1 1 n (G.timedMax F (t+1) (G.next x i j))
          (op.after (r,i,j)) (G.next x i j) := by
      have hx' : dist (G.next x i j) origin≤D*((t+1:ℕ):ℝ) := by
        have h := dist_triangle (G.next x i j) x origin
        push_cast
        linarith [hD x i j]
      have he' : t+1+n=t+(n+1) := by omega
      have h' := ih (t+1) (G.next x i j) hx' (by simpa only [he'] using hE) (op.after (r,i,j))
      dsimp [pay]
      linarith
    have hs : (G.timedMax F t x).first []=i₁ := by rfl
    have ht : (G.timedMax F t x).answer [] (op.first [])=i₂ := by rfl
    have hb₁ := hbranch true i₁ (op.answer [] i₁)
    have hb₂ := hbranch false i₂ (op.first [])
    rw [Finset.sum_range_succ']
    have he : ∑ k∈Finset.range n, err (t+(k+1))=∑ k∈Finset.range n, err (t+1+k) := by
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      omega
    rw [he,add_zero]
    push_cast
    cases rule <;> simp only [policyPayoff,hs,ht,timedMax_after,one_mul] <;>
      simp only [matrixValue] at hh <;> linarith

theorem timedMin_guarantee (rule : Rule) (F : ℕ → X → ℝ) (err : ℕ → ℝ) (h : ℝ)
    (origin : X) {D : ℝ} (hD : ∀ x i j, dist (G.next x i j) x≤D)
    (hstep : ∀ (t : ℕ) (x : X), dist x origin≤D*t → G.T rule (F (t+1)) x≤h+F t x+err t)
    (n t : ℕ) (x : X) (hx : dist x origin≤D*t) (E : ℝ)
    (hE : ∀ y, dist y origin≤D*((t+n:ℕ):ℝ) → -E≤F (t+n) y) (op : MaxPolicy I J) :
    G.policyPayoff rule 1 1 n op (G.timedMin F t x) x≤h*n+F t x+E+(∑ k∈Finset.range n, err (t+k)) := by
  induction n generalizing t x op with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_add,Finset.range_zero,Finset.sum_empty,add_zero,policyPayoff]
    have hh : -E≤F t x := by simpa using hE x (by simpa using hx)
    linarith
  | succ n ih =>
    let pay := fun i j => G.reward x i j+F (t+1) (G.next x i j)
    let j₁ := argmin (fun j => pay (op.first []) j)
    let j₂ := argmin (fun j => finiteMax (fun i => pay i j))
    have h₁ : pay (op.first []) j₁≤maxFirstValue pay := le_finiteMax (fun i => finiteMin (pay i)) (op.first [])
    have h₂ : pay (op.answer [] j₂) j₂≤minFirstValue pay := le_finiteMax (fun i => pay i j₂) (op.answer [] j₂)
    have hh := hstep t x hx
    simp only [Game.T,Game.bellman,one_mul] at hh
    change matrixValue rule pay≤h+F t x+err t at hh
    have hbranch (r : Bool) (i : I) (j : J) :
      G.reward x i j+G.policyPayoff rule 1 1 n (op.after (r,i,j))
        (G.timedMin F (t+1) (G.next x i j)) (G.next x i j)≤
        pay i j+h*n+E+(∑ k∈Finset.range n, err (t+1+k)) := by
      have hx' : dist (G.next x i j) origin≤D*((t+1:ℕ):ℝ) := by
        have h := dist_triangle (G.next x i j) x origin
        push_cast
        linarith [hD x i j]
      have he' : t+1+n=t+(n+1) := by omega
      have h' := ih (t+1) (G.next x i j) hx' (by simpa only [he'] using hE) (op.after (r,i,j))
      dsimp [pay]
      linarith
    have hs : (G.timedMin F t x).first []=j₂ := by rfl
    have ht : (G.timedMin F t x).answer [] (op.first [])=j₁ := by rfl
    have hb₁ := hbranch true (op.first []) j₁
    have hb₂ := hbranch false (op.answer [] j₂) j₂
    rw [Finset.sum_range_succ']
    have he : ∑ k∈Finset.range n, err (t+(k+1))=∑ k∈Finset.range n, err (t+1+k) := by
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      omega
    rw [he,add_zero]
    push_cast
    cases rule <;> simp only [policyPayoff,hs,ht,timedMin_after,one_mul] <;>
      simp only [matrixValue] at hh <;> linarith

end Game
end
end FiniteRange.Games
