import FiniteRange.Games.Assembly.TailEvent
import FiniteRange.Games.Assembly.ObservedTreeDiscountTest
import FiniteRange.Games.Assembly.ExponentialBoxes
import FiniteRange.Games.TreeSlope

/-! O3 for observed turn trees. The uniform site tail plus deterministic
slope Lipschitz estimates gives compact proportional-box horizon tails. -/
open MeasureTheory Filter Set Topology Real FiniteRange.Shared
namespace FiniteRange.Games
noncomputable section
variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  [Fintype A] [Nonempty A]

def observedTreeHorizonBad (tree : TurnTree A) (q : A→Site d) (g : Ω→PayoffField (Site d) A Unit)
    (h : Space d→ℝ) (R P ε : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ x : Site d, ∃ p : Space d, dist (embed x) 0≤R*n ∧ ‖p‖≤P ∧
    ε < |tree.tiltedTotal q p (g ω) n x/n-h p|}

def observedTreeDiscountBad (tree : TurnTree A) (q : A→Site d) (g : Ω→PayoffField (Site d) A Unit)
    (h : Space d→ℝ) (R P ε t : ℝ) : Set Ω :=
  {ω | ∃ x : Site d, ∃ p : Space d, dist (embed x) 0≤R*t ∧ ‖p‖≤P ∧
    ε < |tree.discountValue q (fun x l => g ω x l ()-linearPotential p (q l)) (1/t) x-h p|}

theorem functional_box_exp (F : ℕ→Site d→Ω→ℝ) (v R ε : ℝ)
    (htail : ∃ c C : ℝ, 0<c∧0<C∧∀ᶠ n : ℕ in atTop, ∀ x : Site d,
      μ.real {ω | ε< |F n x ω-v|}≤C*Real.exp (-c*n)) :
    ∀ᶠ z in expHorizons.good μ, ∀ x : Site d, dist (embed x) 0≤R*z.1 → |F z.1 x z.2-v|≤ε := by
  classical
  obtain ⟨c,C,hc,hC,ht⟩ := htail
  obtain ⟨D,hD⟩ := exists_nat_gt R
  obtain ⟨K,hK,habs⟩ := polynomial_exp_absorb d hc D
  rw [expHorizons.eventually_pair μ]
  refine ⟨c/2,C*K,half_pos hc,mul_pos hC hK,?_⟩
  filter_upwards [ht,eventually_gt_atTop (0:ℕ)] with n hn hn'
  let S := (latticeBall_finite (0:Site d) (D*n)).toFinset
  let E (x : S) := {ω | ε< |F n x ω-v|}
  have hsub : {ω | ¬ ∀ x : Site d, dist (embed x) 0≤R*n → |F n x ω-v|≤ε}⊆⋃ x : S,E x := by
    intro ω hw
    push Not at hw
    obtain ⟨x,hx,hbad⟩ := hw
    have hx' := hx.trans (mul_le_mul_of_nonneg_right hD.le (Nat.cast_nonneg n))
    exact mem_iUnion.mpr ⟨⟨x,(latticeBall_finite (0:Site d) (D*n)).mem_toFinset.mpr
      (by simpa [embed_zero] using hx')⟩,hbad⟩
  have hcard : (S.card:ℝ)≤((2*D*n+1:ℕ):ℝ)^d := by
    have h := latticeBall_card_bound (0:Site d) D n
    change S.card≤_ at h
    exact_mod_cast h
  calc
    _ ≤ μ.real (⋃ x : S,E x) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ x : S, μ.real (E x) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _x : S, C*Real.exp (-c*n) := Finset.sum_le_sum fun x _ => hn x
    _ = (S.card:ℝ)*C*Real.exp (-c*n) := by simp; ring
    _ ≤ C*(((2*D*n+1:ℕ):ℝ)^d*Real.exp (-c*n)) := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hC.le) (Real.exp_pos (-c*n)).le
      exact hh.trans_eq (by ring)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (habs n hn') hC.le
      rw [show -(c/2)*(n:ℝ)= -c*n/2 by ring]
      simpa only [mul_assoc] using hh

omit [Fintype A] [Nonempty A] in
theorem observed_tree_compact_horizon_tail (tree : TurnTree A) (q : A→Site d)
    (g : Ω→PayoffField (Site d) A Unit) (h : Space d→ℝ) {D : ℝ}
    (hD : 0≤D) (hq : ∀ l, ‖embed (q l)‖≤D) (hh : ∀ p r, |h p-h r|≤D*dist p r)
    (ht : ∀ p ε, 0<ε → ∃ c C : ℝ, 0<c∧0<C∧∀ᶠ n : ℕ in atTop, ∀ x : Site d,
      μ.real {ω | ε< |tree.tiltedTotal q p (g ω) n x/n-h p|}≤C*Real.exp (-c*n))
    (R P ε : ℝ) (he : 0<ε) : expHorizons.small
      (fun n => μ.real (observedTreeHorizonBad tree q g h R P ε n)) := by
  classical
  let δ := ε/(4*(D+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  let Q : Set (Space d) := Metric.closedBall 0 P
  have hcover : Q⊆⋃ p : Space d, Metric.ball p δ := by
    intro p _
    exact mem_iUnion.mpr ⟨p,by simpa using hδ⟩
  obtain ⟨N,hN⟩ := (isCompact_closedBall (0:Space d) P).elim_finite_subcover
    (fun p : Space d => Metric.ball p δ) (fun _ => Metric.isOpen_ball) hcover
  have hpt (p : Space d) : ∀ᶠ z in expHorizons.good μ, ∀ x : Site d,
      dist (embed x) 0≤R*z.1 → |tree.tiltedTotal q p (g z.2) z.1 x/z.1-h p|≤ε/2 :=
    functional_box_exp (fun n x ω => tree.tiltedTotal q p (g ω) n x/n) (h p) R (ε/2) (ht p _ (half_pos he))
  have hnet : ∀ᶠ z in expHorizons.good μ, ∀ p∈N, ∀ x : Site d,
      dist (embed x) 0≤R*z.1 → |tree.tiltedTotal q p (g z.2) z.1 x/z.1-h p|≤ε/2 :=
    (eventually_all_finset N).mpr (fun p _ => hpt p)
  have hgood : ∀ᶠ z in expHorizons.good μ, ∀ (x : Site d) (p : Space d),
      dist (embed x) 0≤R*z.1 → ‖p‖≤P →
      |tree.tiltedTotal q p (g z.2) z.1 x/z.1-h p|≤ε := by
    filter_upwards [hnet,rate_pos expHorizons μ] with z hz hn x p hx hp
    have hp' : p∈Q := by simpa [Q,Metric.mem_closedBall,dist_zero_right] using hp
    obtain ⟨r,hr⟩ := mem_iUnion.mp (hN hp')
    obtain ⟨hrN,hrp⟩ := mem_iUnion.mp hr
    have hdist : dist p r<δ := Metric.mem_ball.mp hrp
    have hδ' : D*dist p r≤ε/4 := by
      apply (mul_le_mul_of_nonneg_left hdist.le hD).trans
      dsimp [δ]
      exact (mul_le_mul_of_nonneg_right (show D≤D+1 by linarith) (by positivity)).trans_eq (by field_simp)
    have h₁ := tree.tiltedTotal_average_lip q (g z.2) hq hD p r hn x
    have h₂ := hz r hrN x hx
    have h₃ := hh r p
    rw [dist_comm r p] at h₃
    let a := tree.tiltedTotal q p (g z.2) z.1 x/z.1
    let b := tree.tiltedTotal q r (g z.2) z.1 x/z.1
    change |a-h p|≤ε
    rw [show a-h p=(a-b)+((b-h r)+(h r-h p)) by ring]
    exact (abs_add_le _ _).trans (by
      have htri := abs_add_le (b-h r) (h r-h p)
      dsimp [a,b] at *
      linarith only [h₁,h₂,h₃,hδ',htri])
  rw [expHorizons.eventually_pair μ] at hgood
  apply expHorizons.mono _ hgood
  exact Eventually.of_forall fun n => measureReal_mono (by
    rintro ω ⟨x,p,hx,hp,hbad⟩ hgood
    exact (not_le.mpr hbad) (hgood x p hx hp))

end
end FiniteRange.Games
