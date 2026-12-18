import FiniteRange.Games.OnePlayerStationary
import Mathlib.Dynamics.Ergodic.Function

/-! O2: the unrestricted one-player limit is constant on each actual
move-group translate. An ergodic nonzero allowed shift makes the limit
at every stationary start a common deterministic constant. -/

open MeasureTheory ProbabilityTheory Filter Topology

namespace FiniteRange.Games

noncomputable section

variable {X A : Type*} [AddCommGroup X] [DecidableEq X] [Countable X]
variable [Fintype A] [Nonempty A] [DecidableEq A]

/-- The pointwise invariance extends from the individual generators to
all signed integer combinations of the allowed moves. -/
theorem onePlayer_limit_group (q : A → X) (g : X → A → ℝ) (rule : Rule)
    (hstep : ∀ x i, onePlayerLimit q rule g (x+q i)=onePlayerLimit q rule g x)
    (z : X) (hz : z∈AddSubgroup.closure (Set.range q)) (x : X) :
    onePlayerLimit q rule g (x+z)=onePlayerLimit q rule g x := by
  have h : ∀ y, onePlayerLimit q rule g (y+z)=onePlayerLimit q rule g y := by
    induction hz using AddSubgroup.closure_induction with
    | mem z hz => obtain ⟨i,rfl⟩ := hz; exact fun x => hstep x i
    | zero => intro x; simp
    | add a b ha hb h₁ h₂ => intro x; rw [← add_assoc,h₂,h₁]
    | neg a ha h₁ =>
      intro x
      have h := h₁ (x-a)
      rwa [sub_add_cancel,sub_eq_add_neg,eq_comm] at h
  exact h x

/-- Measurability of the limiting variable on the common convergence
event, obtained by measurable finite-horizon values. -/
theorem onePlayerLimit_aemeasurable (μ : Measure (X → A → ℝ))
    (q : A → X) (rule : Rule) (x : X)
    (hc : ∀ᵐ g ∂μ, Tendsto (fun n => (singlePlayerGame q g).average rule n x) atTop
      (𝓝 (onePlayerLimit q rule g x))) : AEMeasurable (fun g => onePlayerLimit q rule g x) μ := by
  apply aemeasurable_of_tendsto_metrizable_ae' (f := fun n g => (singlePlayerGame q g).average rule n x)
  · intro n
    exact ((measurable_evaluation (I := A) (J := Unit) (fun x i j => x+q i)
      (fun (g : X → A → ℝ) x i (_ : Unit) => g x i) (by fun_prop) rule 1 1 n x).div_const (n:ℝ)).aemeasurable
  · exact hc

theorem onePlayer_limit_deterministic (μ : Measure (X → A → ℝ)) [IsProbabilityMeasure μ]
    (q : A → X) (rule : Rule) {B : ℝ} (hB : 0≤B)
    (hpay : ∀ᵐ g ∂μ, ∀ x i, 0≤g x i∧g x i≤B)
    (hstat : ∀ z, MeasurePreserving (shiftField z) μ μ)
    (i : A) (hi : q i≠0) (herg : Ergodic (shiftField (q i)) μ)
    (hX14 : X14Subadditive μ) :
    ∃ v : ℝ, 0≤v ∧ v≤B ∧ ∀ᵐ g ∂μ, ∀ x,
      Tendsto (fun n => (singlePlayerGame q g).average rule n x) atTop (𝓝 v) := by
  have hconv := all_start_limit_ae μ q ⟨i,hi⟩ rule hB hpay hstat hX14
  have hstep := onePlayer_limits_equal_moves μ q rule hB hpay hstat hconv
  obtain ⟨v,hv⟩ := herg.ae_eq_const_of_ae_eq_comp₀
    (onePlayerLimit_aemeasurable μ q rule 0 (hconv.mono fun _ h => h 0)).nullMeasurable
    (by filter_upwards [hstep] with g hg
        change onePlayerLimit q rule (shiftField (q i) g) 0=onePlayerLimit q rule g 0
        rw [onePlayerLimit_shift]
        simpa using hg 0 i)
  have hsame (x : X) : ∀ᵐ g ∂μ, onePlayerLimit q rule g x=v := by
    filter_upwards [(hstat x).quasiMeasurePreserving.ae hv] with g hg
    change onePlayerLimit q rule (shiftField x g) 0=v at hg
    rwa [onePlayerLimit_shift,zero_add] at hg
  have hall := ae_all_iff.mpr hsame
  have hbnd : ∀ᵐ g ∂μ, 0≤v ∧ v≤B := by
    filter_upwards [hv,hpay,hconv] with g he hp hc
    have hh := hc 0
    change onePlayerLimit q rule g 0=v at he
    rw [he] at hh
    exact ⟨ge_of_tendsto hh (Eventually.of_forall fun n =>
      (onePlayer_average_range q g rule hB hp 0 n).1),
      le_of_tendsto hh (Eventually.of_forall fun n => (onePlayer_average_range q g rule hB hp 0 n).2)⟩
  obtain ⟨g,hvB⟩ := hbnd.exists
  refine ⟨v,hvB.1,hvB.2,?_⟩
  filter_upwards [hconv,hall] with g hc hs x
  rw [← hs x]
  exact hc x

end
end FiniteRange.Games
