import FiniteRange.Games.Assembly.GameConclusion
import FiniteRange.Games.PolicyDiscountGuarantee
import FiniteRange.Games.AverageValue

/-! L7. Expected guarantees follow on the event of convergence
on proportional balls, even without any quantitative estimates. -/
open MeasureTheory Filter
namespace FiniteRange.Games
open scoped LatticeDistance RealInnerProductSpace
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {q : I→J→Site d} {g : Ω→PayoffField (Site d) I J} {rule : Rule}

def AveragePolicies {X : Type*} (G : Game X I J) (rule : Rule) (y : X) (h : ℝ) : Prop :=
  (∃ max : MaxPolicy I J, ∃ min : MinPolicy I J, ∀ δ>0, ∃ N : ℕ, ∃ r>0,
    (∀ n≥N, (∀ op : MinPolicy I J, h-δ≤G.policyAverage rule max op y n) ∧
      (∀ op : MaxPolicy I J, G.policyAverage rule op min y n≤h+δ)) ∧
    ∀ rate, 0<rate → rate≤1 → rate≤r →
      (∀ op : MinPolicy I J, h-δ≤G.infinitePolicyPayoff rule rate max op y) ∧
      (∀ op : MaxPolicy I J, G.infinitePolicyPayoff rule rate op min y≤h+δ)) ∧
  ((⨆ max, ⨅ min, liminf (G.policyAverage rule max min y) atTop)=h ∧
    (⨅ min, ⨆ max, liminf (G.policyAverage rule max min y) atTop)=h) ∧
  ((⨆ max, ⨅ min, limsup (G.policyAverage rule max min y) atTop)=h ∧
    (⨅ min, ⨆ max, limsup (G.policyAverage rule max min y) atTop)=h)

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem translate_pay (q : I→J→Site d) (y : Site d) (g : Ω→PayoffField (Site d) I J)
    (ω : Ω) (p : moveSpan q) (x : moveGroup q) (i : I) (j : J) :
    (translateGame q y g ω p).reward x i j = (sampleGame q g ω p.val).reward (y+x.val) i j := by
  change g ω (y+x.val) i j-⟪p,moveGroupPosition q (liftMove q i j)⟫=
    g ω (y+x.val) i j-linearPotential p.val (q i j)
  rw [Submodule.coe_inner]
  rfl

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem translate_policy (q : I→J→Site d) (y : Site d) (g : Ω→PayoffField (Site d) I J)
    (ω : Ω) (p : moveSpan q) (rule : Rule) (a b : ℝ) (n : ℕ)
    (max : MaxPolicy I J) (min : MinPolicy I J) (x : moveGroup q) :
    (translateGame q y g ω p).policyPayoff rule a b n max min x =
      (sampleGame q g ω p.val).policyPayoff rule a b n max min (y+x.val) := by
  induction n generalizing x max min with
  | zero => rfl
  | succ n ih =>
    have hs (i : I) (j : J) :
        y+((translateGame q y g ω p).next x i j).val=(sampleGame q g ω p.val).next (y+x.val) i j :=
      (add_assoc y x.val (q i j)).symm
    simp only [Game.policyPayoff,translate_pay,ih,hs]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem expected_average_values {M D : ℝ} {v : moveSpan q→ℝ}
    (hg : StandingHypotheses μ g M) (hb : ∀ i j, ‖embed (q i j)‖≤D)
    (hc : GameConvergence μ q g rule v D) :
    ∀ᵐ ω ∂μ, ∀ (p : moveSpan q) (y : Site d),
      AveragePolicies (sampleGame q g ω p.val) rule y (v p) := by
  filter_upwards [hg.bounded,hc.2.1] with ω hpay hw p y
  let G := translateGame q y g ω p
  let B := max (M+D*‖p.val‖) |v p|
  have hv : |v p|≤B := le_max_right _ _
  have hB := (abs_nonneg _).trans hv
  have hd : ∀ x i j, dist (G.next x i j) x≤D := by
    intro x i j
    change dist (embed (x.val+q i j)) (embed x.val)≤D
    rw [move_length]
    exact hb i j
  have hp : ∀ x i j, |G.reward x i j|≤B := by
    intro x i j
    dsimp [G]
    rw [translate_pay]
    exact (sampleGame_bound q g ω p.val hpay hb _ _ _).trans (le_max_left _ _)
  have hl : ∀ A≥0, ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ x, dist x 0≤A*n →
      |G.average rule n x-v p|≤ε := by
    intro A hA ε he
    apply eventually_atTop.mp
    exact ((hw.1 y {p} isCompact_singleton).1 A hA ε he).mono fun n hn => hn ⟨p,rfl⟩
  have ha : AveragePolicies G rule 0 (v p) :=
    ⟨G.average_and_discount_policies rule hB hv hd hp 0 hl,
      G.average_prefix_limit_values rule hB hv hd hp 0 hl⟩
  have he (max : MaxPolicy I J) (min : MinPolicy I J) : G.policyAverage rule max min 0 =
      (sampleGame q g ω p.val).policyAverage rule max min y := by
    funext n
    simp only [G,Game.policyAverage,translate_policy,AddSubgroup.coe_zero,add_zero]
  have hi (r : ℝ) (max : MaxPolicy I J) (min : MinPolicy I J) :
      G.infinitePolicyPayoff rule r max min 0 =
      (sampleGame q g ω p.val).infinitePolicyPayoff rule r max min y := by
    simp only [G,Game.infinitePolicyPayoff,translate_policy,AddSubgroup.coe_zero,add_zero]
  simpa only [AveragePolicies,he,hi] using ha

end
end FiniteRange.Games
