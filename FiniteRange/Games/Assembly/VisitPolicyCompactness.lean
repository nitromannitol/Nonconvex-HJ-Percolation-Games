import FiniteRange.Games.StoppedVisit
import Mathlib.Topology.Compactness.Compact

/-! S2. Bounds on every finite optimal hitting cost supply a single
infinite observed-history visiting policy, by compactness of the finite
action choices at all histories. This completes the passage from
finite-cost concatenation to the expected-time visiting hypothesis. -/
open Set Filter Topology
namespace FiniteRange.Games
noncomputable section
variable {I J X : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

abbrev MinChoices (I J : Type*) := (History I J→J) × (History I J→I→J)

def MinChoices.policy (u : MinChoices I J) : MinPolicy I J := ⟨u.1,u.2⟩

def MinChoices.after (t : ObservedTurn I J) (u : MinChoices I J) : MinChoices I J :=
  ⟨fun h => u.1 (t::h),fun h i => u.2 (t::h) i⟩

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem MinChoices.policy_after (u : MinChoices I J) (t : ObservedTurn I J) :
    (MinChoices.after t u).policy=u.policy.after t := rfl

section Continuity
variable [TopologicalSpace J] [DiscreteTopology J]

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [DiscreteTopology J] in
theorem MinChoices.continuous_after (t : ObservedTurn I J) :
    Continuous (MinChoices.after t : MinChoices I J→MinChoices I J) := by
  apply Continuous.prodMk
  · exact continuous_pi fun h => (continuous_apply (t::h)).comp continuous_fst
  · exact continuous_pi fun h => (continuous_apply (t::h)).comp continuous_snd

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem Game.policyPayoff_locally_constant (G : Game X I J) (rule : Rule)
    (a b : ℝ) (n : ℕ) (max : MaxPolicy I J) (x : X) (u : MinChoices I J) :
    ∀ᶠ v in 𝓝 u, G.policyPayoff rule a b n max v.policy x =
      G.policyPayoff rule a b n max u.policy x := by
  induction n generalizing max x u with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    let i := max.first []
    let j := u.1 []
    let j' := u.2 [] i
    let i' := max.answer [] j
    let t₁ : ObservedTurn I J := (true,i,j')
    let t₂ : ObservedTurn I J := (false,i',j)
    have hfirst : ∀ᶠ v : MinChoices I J in 𝓝 u, v.1 []=j := by
      have ht : Tendsto (fun v : MinChoices I J => v.1 []) (𝓝 u) (𝓝 j) :=
        ((continuous_apply ([] : History I J)).comp continuous_fst).continuousAt
      rwa [nhds_discrete J,tendsto_pure] at ht
    have hanswer : ∀ᶠ v : MinChoices I J in 𝓝 u, v.2 [] i=j' := by
      have ht : Tendsto (fun v : MinChoices I J => v.2 [] i) (𝓝 u) (𝓝 j') :=
        ((continuous_apply i).comp ((continuous_apply ([] : History I J)).comp continuous_snd)).continuousAt
      rwa [nhds_discrete J,tendsto_pure] at ht
    have hT₁ : Tendsto (MinChoices.after t₁ : MinChoices I J→MinChoices I J)
        (𝓝 u) (𝓝 (MinChoices.after t₁ u)) := (MinChoices.continuous_after t₁).continuousAt
    have hT₂ : Tendsto (MinChoices.after t₂ : MinChoices I J→MinChoices I J)
        (𝓝 u) (𝓝 (MinChoices.after t₂ u)) := (MinChoices.continuous_after t₂).continuousAt
    have h₁ := hT₁.eventually (ih (max.after t₁) (G.next x i j') (MinChoices.after t₁ u))
    have h₂ := hT₂.eventually (ih (max.after t₂) (G.next x i' j) (MinChoices.after t₂ u))
    filter_upwards [hfirst,hanswer,h₁,h₂] with v hv ha h₁ h₂
    have hfv : v.policy.first []=j := hv
    have hav : v.policy.answer [] i=j' := ha
    have hfu : u.policy.first []=j := rfl
    have hau : u.policy.answer [] i=j' := rfl
    have hb₁ : G.policyPayoff rule a b n (max.after (true,max.first [],j'))
        (v.policy.after (true,max.first [],j')) (G.next x (max.first []) j') =
        G.policyPayoff rule a b n (max.after (true,max.first [],j'))
        (u.policy.after (true,max.first [],j')) (G.next x (max.first []) j') := by
      simpa only [MinChoices.policy_after,t₁,i] using h₁
    have hb₂ : G.policyPayoff rule a b n (max.after (false,max.answer [] j,j))
        (v.policy.after (false,max.answer [] j,j)) (G.next x (max.answer [] j) j) =
        G.policyPayoff rule a b n (max.after (false,max.answer [] j,j))
        (u.policy.after (false,max.answer [] j,j)) (G.next x (max.answer [] j) j) := by
      simpa only [MinChoices.policy_after,t₂,i'] using h₂
    have hav' : v.policy.answer [] (max.first [])=j' := ha
    have hau' : u.policy.answer [] (max.first [])=j' := rfl
    cases rule <;> simp only [Game.policyPayoff,hfv,hav',hfu,hau',hb₁,hb₂]

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem Game.continuous_policyPayoff_min (G : Game X I J) (rule : Rule)
    (a b : ℝ) (n : ℕ) (max : MaxPolicy I J) (x : X) :
    Continuous (fun u : MinChoices I J => G.policyPayoff rule a b n max u.policy x) := by
  rw [continuous_iff_continuousAt]
  intro u
  exact tendsto_const_nhds.congr' ((G.policyPayoff_locally_constant rule a b n max x u).mono fun _ he => he.symm)

end Continuity

variable [DecidableEq X]

theorem Game.MinVisitBound.forces {G : Game X I J} {rule : Rule} {x target : X} {C : ℝ}
    (h : G.MinVisitBound rule x target C) : G.ForcesMinVisit rule x target C := by
  letI : TopologicalSpace J := ⊥
  letI : DiscreteTopology J := ⟨rfl⟩
  let H := G.visitGame target
  let E : ℕ→Set (MinChoices I J) := fun n =>
    {u | ∀ max : MaxPolicy I J, H.policyPayoff rule 1 1 n max u.policy x≤C}
  have hclosed (n : ℕ) : IsClosed (E n) := by
    change IsClosed {u : MinChoices I J | ∀ max : MaxPolicy I J,
      H.policyPayoff rule 1 1 n max u.policy x≤C}
    rw [show {u : MinChoices I J | ∀ max : MaxPolicy I J,
        H.policyPayoff rule 1 1 n max u.policy x≤C} =
        ⋂ max : MaxPolicy I J, {u | H.policyPayoff rule 1 1 n max u.policy x≤C} by ext; simp]
    exact isClosed_iInter fun max => isClosed_le
      (H.continuous_policyPayoff_min rule 1 1 n max x) continuous_const
  have hmono (n : ℕ) : E (n+1) ⊆ E n := by
    intro u hu max
    have hi := G.hit_policy_increment rule target n max u.policy x
    have hnon := G.survivalProb_nonneg rule target n max u.policy x
    exact (by linarith : H.policyPayoff rule 1 1 n max u.policy x≤
      H.policyPayoff rule 1 1 (n+1) max u.policy x).trans (hu max)
  have hnonempty (n : ℕ) : (E n).Nonempty := by
    let p := MinPolicy.ofPlan (H.minOptimal rule 1 1 n x)
    refine ⟨(p.first,p.answer),fun max => ?_⟩
    change H.policyPayoff rule 1 1 n max p x≤C
    rw [H.policyPayoff_truncate,MinPolicy.truncate_ofPlan]
    exact (H.minOptimal_le_evaluation rule 1 1 zero_le_one n x _).trans (h n)
  obtain ⟨u,hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    E hmono hnonempty (hclosed 0).isCompact hclosed
  refine ⟨u.policy,fun max n => ?_⟩
  rw [← H.policyPayoff_truncate]
  exact (mem_iInter.mp hu n) max

end
end FiniteRange.Games
