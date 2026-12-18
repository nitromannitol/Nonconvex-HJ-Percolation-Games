import FiniteRange.Games.Assembly.ObservedTreeCompactTail
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! O3: the positive-progress observed tree gives a deterministic
Lipschitz limit on one common event for both normalized evaluations,
with exponential deviations on compact slope and proportional boxes. -/
open MeasureTheory Filter Set Topology Real FiniteRange.Shared
open scoped ENNReal
namespace FiniteRange.Games
noncomputable section
variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  [Fintype A] [Nonempty A]

local instance (priority:=2000) observedConclusionMetric : MetricSpace (Site d) := euclideanMetric d
local instance (priority:=2000) observedConclusionPseudo : PseudoMetricSpace (Site d) :=
  (euclideanMetric d).toPseudoMetricSpace
local instance (priority:=2000) observedConclusionDist : Dist (Site d) :=
  (euclideanMetric d).toPseudoMetricSpace.toDist

omit [Fintype A] [Nonempty A] in
theorem observed_tree_discount_domination (tree : TurnTree A) (q : A→Site d)
    (g : Ω→PayoffField (Site d) A Unit) (h : Space d→ℝ)
    {M D R P ε : ℝ} (hM : 0≤M) (hD : 0≤D) (hR : 0≤R) (hP : 0≤P) (he : 0<ε)
    (hq : ∀ l, ‖embed (q l)‖≤D) (hh : ∀ p r, |h p-h r|≤D*dist p r)
    (hg : ∀ᵐ ω ∂μ, ∀ x l, |g ω x l ()|≤M) :
    ∃ δ R' : ℝ, 0<δ ∧ 0≤R' ∧ ∀ᶠ t : ℝ in atTop,
      μ.real (observedTreeDiscountBad tree q g h R P ε t)≤
        μ.real (observedTreeHorizonBad tree q g h R' P (ε/2) ⌊δ*t⌋₊) := by
  let B := max M |h 0|+D*P
  have hB : 0≤B := add_nonneg (hM.trans (le_max_left _ _)) (mul_nonneg hD hP)
  obtain ⟨δ,R',hδ,hR',ht⟩ := observed_tree_discount_test_parameters
    (X:=Site d) (L:=A) hB hD hR he
  refine ⟨δ,R',hδ,hR',?_⟩
  filter_upwards [ht] with t htest
  have hsub : observedTreeDiscountBad tree q g h R P ε t ≤ᵐ[μ]
      observedTreeHorizonBad tree q g h R' P (ε/2) ⌊δ*t⌋₊ := by
    filter_upwards [hg] with ω hw hbad
    obtain ⟨x,p,hx,hp,hn⟩ := hbad
    let f := fun x l => g ω x l ()-linearPotential p (q l)
    have hval : |h p|≤B := by
      have hi := hh p 0
      rw [dist_zero_right] at hi
      have htri := abs_add_le (h p-h 0) (h 0)
      rw [sub_add_cancel] at htri
      dsimp [B]
      linarith only [hi,htri,le_max_right M |h 0|,mul_le_mul_of_nonneg_left hp hD]
    have hpay (x : Site d) (l : A) : |f x l|≤B := by
      have htilt := (linearPotential_bound p (q l)).trans (mul_le_mul hp (hq l) (norm_nonneg _) hP)
      dsimp [f,B]
      exact (abs_sub _ _).trans (by linarith only [hw x l,htilt,le_max_left M |h 0|])
    have hmove (x : Site d) (l : A) : dist (x+q l) x≤D := by
      change dist (embed (x+q l)) (embed x)≤D
      rw [embed_add,dist_eq_norm,add_sub_cancel_left]
      exact hq l
    by_contra hb
    have hhor (y : Site d) (hy : dist y 0≤R'*(⌊δ*t⌋₊:ℝ)) :
        |tree.total q f ⌊δ*t⌋₊ y/⌊δ*t⌋₊-h p|≤ε/2 := by
      apply le_of_not_gt
      intro hn'
      apply hb
      refine ⟨y,p,?_,hp,hn'⟩
      change dist (embed y) (embed 0)≤_ at hy
      simpa only [embed_zero] using hy
    have hx' : dist x 0≤R*t := by
      change dist (embed x) (embed 0)≤_
      simpa only [embed_zero] using hx
    exact hn.not_ge (htest tree q f 0 (h p) hval hpay hmove hhor x hx')
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)

omit [Fintype A] [Nonempty A] in
theorem observed_tree_exp_discount (tree : TurnTree A) (q : A→Site d)
    (g : Ω→PayoffField (Site d) A Unit) (h : Space d→ℝ)
    {M D : ℝ} (hM : 0≤M) (hD : 0≤D) (hq : ∀ l, ‖embed (q l)‖≤D)
    (hh : ∀ p r, |h p-h r|≤D*dist p r)
    (hg : ∀ᵐ ω ∂μ, ∀ x l, |g ω x l ()|≤M)
    (ht : ∀ R P ε, 0<ε → expHorizons.small
      (fun n => μ.real (observedTreeHorizonBad tree q g h R P ε n)))
    (R P ε : ℝ) (hR : 0≤R) (hP : 0≤P) (he : 0<ε) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ t : ℝ in atTop,
      μ.real (observedTreeDiscountBad tree q g h R P ε t)≤C*Real.exp (-c*t) := by
  obtain ⟨δ,R',hδ,hR',hd⟩ := observed_tree_discount_domination tree q g h hM hD hR hP he hq hh hg
  obtain ⟨c,C,hc,hC,hb⟩ := ht R' P (ε/2) (half_pos he)
  refine ⟨c*δ/2,C,by positivity,hC,?_⟩
  filter_upwards [hd,(block_age_top hδ).eventually hb,block_age_lower hδ] with t hdom htail hl
  apply (hdom.trans htail).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hl hc.le]

omit [Fintype A] [Nonempty A] in
theorem observed_tree_horizon_common (tree : TurnTree A) (q : A→Site d)
    (g : Ω→PayoffField (Site d) A Unit) (h : Space d→ℝ)
    (ht : ∀ R P ε, 0<ε → expHorizons.small
      (fun n => μ.real (observedTreeHorizonBad tree q g h R P ε n))) :
    ∀ᵐ ω ∂μ, ∀ R≥0, ∀ P≥0, ∀ ε>0, ∀ᶠ n : ℕ in atTop,
      ∀ x : Site d, ∀ p : Space d, dist (embed x) 0≤R*n → ‖p‖≤P →
      |tree.tiltedTotal q p (g ω) n x/n-h p|≤ε := by
  have hcount (R P k : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      ω∉observedTreeHorizonBad tree q g h R P (1/((k:ℝ)+1)) n := by
    let E := fun n => observedTreeHorizonBad tree q g h R P (1/((k:ℝ)+1)) n
    obtain ⟨c,C,hc,hC,hb⟩ := ht R P (1/((k:ℝ)+1)) (by positivity)
    have hs : Summable (fun n : ℕ => C*Real.exp (-c*n)) := by
      have hh := (summable_geometric_of_lt_one (Real.exp_pos (-c)).le
        (by rw [← Real.exp_zero,Real.exp_lt_exp]; linarith)).mul_left C
      have he (n : ℕ) : Real.exp (-c*n)=(Real.exp (-c))^n := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      simpa only [he] using hh
    have hsum : Summable (fun n => μ.real (E n)) :=
      Summable.of_norm_bounded_eventually_nat hs (hb.mono fun n hn => by
        simpa only [Real.norm_of_nonneg measureReal_nonneg] using hn)
    have hl : (∑' n, μ (E n))≠∞ := by
      simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hsum.tsum_ofReal_ne_top
    exact ae_eventually_notMem hl
  have hall := ae_all_iff.mpr fun R => ae_all_iff.mpr fun P => ae_all_iff.mpr fun k => hcount R P k
  filter_upwards [hall] with ω hw R hR P hP ε he
  obtain ⟨R',hR'⟩ := exists_nat_gt R
  obtain ⟨P',hP'⟩ := exists_nat_gt P
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have hk' : 1/((k:ℝ)+1)≤ε := (div_le_iff₀ (by positivity)).mpr (by
    have hh := (div_lt_iff₀ he).mp hk
    nlinarith only [hh,he])
  filter_upwards [hw R' P' k] with n hn x p hx hp
  have hbound : |tree.tiltedTotal q p (g ω) n x/n-h p|≤1/((k:ℝ)+1) :=
    le_of_not_gt (fun hh => hn ⟨x,p,hx.trans (mul_le_mul_of_nonneg_right hR'.le (Nat.cast_nonneg _)),hp.trans hP'.le,hh⟩)
  exact hbound.trans hk'

theorem observed_tree_full_convergence (tree : TurnTree A) (q : A→Site d) (u : Space d) {a : ℝ}
    (ha : 0<a) (hgain : ∀ p : TurnTree.MaxTurnPlan tree, ∀ r : TurnTree.MinTurnPlan tree,
      a≤tree.planValue (fun l => linearPotential u (q l)) p r)
    (g : Ω→PayoffField (Site d) A Unit) {M D : ℝ} (hs : StandingHypotheses μ g M)
    (hq : ∀ l, ‖embed (q l)‖≤D) (hD : 0≤D) :
    ∃ h : Space d→ℝ, (∀ p r, |h p-h r|≤D*dist p r) ∧
      (∀ᵐ ω ∂μ, ∀ R≥0, ∀ P≥0, ∀ ε>0,
        (∀ᶠ n : ℕ in atTop, ∀ x : Site d, ∀ p : Space d,
          dist (embed x) 0≤R*n → ‖p‖≤P →
          |tree.tiltedTotal q p (g ω) n x/n-h p|≤ε) ∧
        (∀ᶠ t : ℝ in atTop, ∀ x : Site d, ∀ p : Space d, dist (embed x) 0≤R*t → ‖p‖≤P →
          |tree.discountValue q (fun y l => g ω y l ()-linearPotential p (q l)) (1/t) x-h p|≤ε)) ∧
      (∀ R P ε, 0<ε → expHorizons.small
        (fun n => μ.real (observedTreeHorizonBad tree q g h R P ε n))) ∧
      ∀ R≥0, ∀ P≥0, ∀ ε>0, ∃ c C : ℝ, 0<c∧0<C∧∀ᶠ t : ℝ in atTop,
        μ.real (observedTreeDiscountBad tree q g h R P ε t)≤C*Real.exp (-c*t) := by
  obtain ⟨h,hh,ht⟩ := observed_tree_limit_function tree q u ha hgain g hs hq hD
  have ht' : ∀ p ε, 0<ε → ∃ c C : ℝ, 0<c∧0<C∧∀ᶠ n : ℕ in atTop, ∀ x : Site d,
      μ.real {ω | ε< |tree.tiltedTotal q p (g ω) n x/n-h p|}≤C*Real.exp (-c*n) := by
    intro p ε he
    obtain ⟨c,hc,ht⟩ := ht p ε he
    exact ⟨c,2,hc,by norm_num,ht⟩
  have htail := observed_tree_compact_horizon_tail tree q g h hD hq hh ht'
  have hpay : ∀ᵐ ω ∂μ, ∀ x l, |g ω x l ()|≤M := hs.bounded.mono fun _ hw x l => hw x l ()
  refine ⟨h,hh,?_,htail,fun R hR P hP ε he =>
    observed_tree_exp_discount tree q g h hs.bound_nonneg hD hq hh hpay htail R P ε hR hP he⟩
  filter_upwards [observed_tree_horizon_common tree q g h htail,hpay] with ω hw hp R hR P hP ε he
  refine ⟨hw R hR P hP ε he,?_⟩
  let B := max M |h 0|+D*P
  have hB : 0≤B := add_nonneg (hs.bound_nonneg.trans (le_max_left _ _)) (mul_nonneg hD hP)
  obtain ⟨δ,R',hδ,hR',htest⟩ := observed_tree_discount_test_parameters
    (X:=Site d) (L:=A) hB hD hR he
  filter_upwards [htest,(block_age_top hδ).eventually (hw R' hR' P hP (ε/2) (half_pos he))]
    with t htest hhor x p hx hp'
  let f := fun y l => g ω y l ()-linearPotential p (q l)
  have hval : |h p|≤B := by
    have hi := hh p 0
    rw [dist_zero_right] at hi
    have htri := abs_add_le (h p-h 0) (h 0)
    rw [sub_add_cancel] at htri
    dsimp [B]
    linarith only [hi,htri,le_max_right M |h 0|,mul_le_mul_of_nonneg_left hp' hD]
  have hpay' (x : Site d) (l : A) : |f x l|≤B := by
    have htilt := (linearPotential_bound p (q l)).trans (mul_le_mul hp' (hq l) (norm_nonneg _) hP)
    dsimp [f,B]
    exact (abs_sub _ _).trans (by linarith only [hp x l,htilt,le_max_left M |h 0|])
  have hmove (x : Site d) (l : A) : dist (x+q l) x≤D := by
    change dist (embed (x+q l)) (embed x)≤D
    rw [embed_add,dist_eq_norm,add_sub_cancel_left]
    exact hq l
  have hhor' (y : Site d) (hy : dist y 0≤R'*(⌊δ*t⌋₊:ℝ)) :
      |tree.total q f ⌊δ*t⌋₊ y/⌊δ*t⌋₊-h p|≤ε/2 := by
    change dist (embed y) (embed 0)≤_ at hy
    exact hhor y p (by simpa only [embed_zero] using hy) hp'
  have hx' : dist x 0≤R*t := by
    change dist (embed x) (embed 0)≤_
    simpa only [embed_zero] using hx
  exact htest tree q f 0 (h p) hval hpay' hmove hhor' x hx'

end
end FiniteRange.Games
