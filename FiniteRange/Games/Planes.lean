import FiniteRange.Games.Dimension
import FiniteRange.Games.AssociationLaw

/-! C6: restriction to each two-dimensional plane of the high-dimensional
field. The old dynamics stay on that plane, and the added moves preserve
the values. -/

open MeasureTheory ProbabilityTheory Filter Topology

namespace FiniteRange.Games.Counterexample

noncomputable section

def planePart {n : ℕ} (x : Site (n+2)) : PlaneSite :=
  (x (firstCoordinate n),x (secondCoordinate n))

def extraPart {n : ℕ} (x : Site (n+2)) : Fin n → ℤ := fun i => x (extraCoordinate i)

def joinPlane (n : ℕ) (z : PlaneSite) (tail : Fin n → ℤ) : Site (n+2) :=
  fun i => if h₀ : i.val = 0 then z.1 else if h₁ : i.val = 1 then z.2
    else tail ⟨i.val-2, by have hi := i.isLt; omega⟩

theorem firstCoordinate_val (n : ℕ) : (firstCoordinate n).val = 0 := rfl
theorem secondCoordinate_val (n : ℕ) : (secondCoordinate n).val = 1 := rfl

theorem planePart_joinPlane (n : ℕ) (z : PlaneSite) (tail : Fin n → ℤ) :
    planePart (joinPlane n z tail) = z := by
  rcases z with ⟨s,t⟩
  simp [planePart,joinPlane,firstCoordinate_val,secondCoordinate_val]

theorem extraPart_joinPlane (n : ℕ) (z : PlaneSite) (tail : Fin n → ℤ) :
    extraPart (joinPlane n z tail) = tail := by
  funext i
  unfold extraPart joinPlane
  have h₀ : ¬ (extraCoordinate i).val = 0 := by simp [extraCoordinate]
  have h₁ : ¬ (extraCoordinate i).val = 1 := by simp [extraCoordinate]
  rw [dif_neg h₀,dif_neg h₁]
  congr 1

theorem joinPlane_split {n : ℕ} (x : Site (n+2)) :
    joinPlane n (planePart x) (extraPart x) = x := by
  funext i
  unfold joinPlane
  split
  · rename_i h
    change x (firstCoordinate n) = x i
    congr 1
    exact Fin.ext h.symm
  · rename_i h₀
    split
    · rename_i h₁
      change x (secondCoordinate n) = x i
      congr 1
      exact Fin.ext h₁.symm
    · rename_i h₁
      change x (extraCoordinate ⟨i.val-2,by have hi := i.isLt; omega⟩) = x i
      congr 1
      apply Fin.ext
      change i.val-2+2 = i.val
      omega

theorem joinPlane_injective (n : ℕ) (tail : Fin n → ℤ) : Function.Injective (fun z => joinPlane n z tail) := by
  intro x y h
  have he := congrArg planePart h
  simpa only [planePart_joinPlane] using he

theorem joinPlane_step (n : ℕ) (z : PlaneSite) (tail : Fin n → ℤ) (dir : Bool) :
    joinPlane n (z+upward dir) tail = joinPlane n z tail+planeJump n dir := by
  funext i
  have hf : i = firstCoordinate n ↔ i.val=0 := Fin.ext_iff
  have hs : i = secondCoordinate n ↔ i.val=1 := Fin.ext_iff
  cases dir <;> by_cases h₀ : i.val=0 <;> by_cases h₁ : i.val=1 <;>
    simp [joinPlane,planeJump,coordinateStep,hf,hs,h₀,h₁,upward]

theorem joinPlane_down (n : ℕ) (z : PlaneSite) (tail : Fin n → ℤ) (dir : Bool) :
    joinPlane n (z-upward dir) tail = joinPlane n z tail-planeJump n dir := by
  have h := joinPlane_step n (z-upward dir) tail dir
  rw [sub_add_cancel] at h
  rw [h,add_sub_cancel_right]

def planeRestriction (n : ℕ) (tail : Fin n → ℤ) (ω : BondField (Site (n+2))) :
    BondField PlaneSite := fun z i => ω (joinPlane n z tail) i

theorem planeRestriction_law (n : ℕ) (tail : Fin n → ℤ) (p : unitInterval) :
    (bondLaw (Site (n+2)) p).map (planeRestriction n tail) = bondLaw PlaneSite p :=
  Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Site (n+2) => bondPairLaw p) (joinPlane_injective n tail)

theorem plane_next (n : ℕ) (tail : Fin n → ℤ) (ω : BondField (Site (n+2)))
    (z : PlaneSite) (i : Row) (j : Column) :
    (game (planeJump n) ω).next (joinPlane n z tail) i j =
      joinPlane n ((game upward (planeRestriction n tail ω)).next z i j) tail := by
  cases i with
  | hold => simp [game,latticeGame,displacement]
  | search => exact (joinPlane_step n z tail j.1).symm
  | descend i =>
    change joinPlane n z tail + displacement (planeJump n) (.descend i) j =
      joinPlane n (z+displacement upward (.descend i) j) tail
    cases h : j.reply i
    · simp only [displacement,h,Bool.false_eq_true,if_false,← sub_eq_add_neg]
      exact (joinPlane_down n z tail i).symm
    · simp [displacement,h]

theorem plane_reward (n : ℕ) (tail : Fin n → ℤ) (ω : BondField (Site (n+2)))
    (z : PlaneSite) (i : Row) (j : Column) :
    (game (planeJump n) ω).reward (joinPlane n z tail) i j =
      (game upward (planeRestriction n tail ω)).reward z i j := by
  cases i <;> rfl

theorem plane_evaluation (n : ℕ) (tail : Fin n → ℤ) (ω : BondField (Site (n+2)))
    (rule : Rule) (a b : ℝ) (k : ℕ) (z : PlaneSite) :
    (game (planeJump n) ω).evaluation rule a b k (joinPlane n z tail) =
      (game upward (planeRestriction n tail ω)).evaluation rule a b k z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [Game.evaluation_succ,Game.evaluation_succ,Game.bellman,Game.bellman]
    congr 1
    funext i j
    rw [plane_reward,plane_next,ih]

theorem plane_discount (n : ℕ) (tail : Fin n → ℤ) (ω : BondField (Site (n+2)))
    (rule : Rule) (rate : ℝ) (z : PlaneSite) :
    (game (planeJump n) ω).discountValue rule rate (joinPlane n z tail) =
      (game upward (planeRestriction n tail ω)).discountValue rule rate z := by
  unfold Game.discountValue Game.discountTrunc
  congr 1
  funext k
  exact plane_evaluation n tail ω rule rate (1-rate) k z

theorem extendedGame_plane_evaluations (n : ℕ) (tail : Fin n → ℤ) (ω : BondField (Site (n+2)))
    (rule : Rule) (k : ℕ) {rate : ℝ} (hr : 0 ≤ rate) (z : PlaneSite) :
    (extendedGame n ω).average rule k (joinPlane n z tail) =
      (game upward (planeRestriction n tail ω)).average rule k z ∧
    (extendedGame n ω).discountValue rule rate (joinPlane n z tail) =
      (game upward (planeRestriction n tail ω)).discountValue rule rate z := by
  constructor
  · unfold Game.average Game.total
    rw [extendedGame_evaluation n ω rule zero_le_one,plane_evaluation]
  · rw [extendedGame_discount n ω rule hr,plane_discount]

def liftedSupport (n : ℕ) (tail : Fin n → ℤ) (S : Finset (PlaneSite×Bool)) :
    Finset (Site (n+2)×Bool) :=
  S.image (fun a => (joinPlane n a.1 tail,a.2))

theorem liftedSupport_readsOnly (n : ℕ) (tail : Fin n → ℤ) {S : Finset (PlaneSite×Bool)}
    {E : Set (BondField PlaneSite)} (h : ReadsOnly E S) :
    ReadsOnly (planeRestriction n tail ⁻¹' E) (liftedSupport n tail S) := by
  intro ω ω' hω
  apply h
  intro a ha
  exact hω (joinPlane n a.1 tail,a.2) (Finset.mem_image.mpr ⟨a,ha,rfl⟩)

theorem liftedSupport_disjoint (n : ℕ) {tail tail' : Fin n → ℤ} (h : tail ≠ tail')
    (S T : Finset (PlaneSite×Bool)) :
    Disjoint (liftedSupport n tail S) (liftedSupport n tail' T) := by
  apply Finset.disjoint_left.mpr
  intro a ha ha'
  obtain ⟨z,hz,heq⟩ := Finset.mem_image.mp ha
  obtain ⟨w,hw,heq'⟩ := Finset.mem_image.mp ha'
  have hsame := congrArg (fun a => extraPart a.1) (heq.trans heq'.symm)
  exact h (by simpa only [extraPart_joinPlane] using hsame)

theorem liftedSupport_escape (n : ℕ) (S : ℕ → Finset (PlaneSite×Bool))
    (hS : ∀ a, ∀ᶠ k in atTop, a ∉ S k) (a : Site (n+2)×Bool) :
    ∀ᶠ k in atTop, ∀ tail : Fin n → ℤ, a ∉ liftedSupport n tail (S k) := by
  filter_upwards [hS (planePart a.1,a.2)] with k hk
  intro tail ha
  obtain ⟨z,hz,heq⟩ := Finset.mem_image.mp ha
  have h₁ : z.1 = planePart a.1 := by
    have h := congrArg (fun a => planePart a.1) heq
    simpa only [planePart_joinPlane] using h
  have h₂ : z.2 = a.2 := congrArg Prod.snd heq
  have hza : z = (planePart a.1,a.2) := Prod.ext h₁ h₂
  exact hk (hza ▸ hz)

end
end FiniteRange.Games.Counterexample
