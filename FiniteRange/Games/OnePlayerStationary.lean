import FiniteRange.Games.SegmentErgodic

/-! O2: all-start one-player horizon convergence under arbitrary bounded
stationary site fields, with a possibly random limit constant on each
move-lattice translate. -/

open Filter Topology MeasureTheory

namespace FiniteRange.Games

noncomputable section

variable {X A : Type*} [AddCommGroup X] [DecidableEq X] [Countable X]
variable [Fintype A] [Nonempty A] [DecidableEq A]

def shiftFieldEquiv (z : X) : (X → A → ℝ) ≃ᵐ (X → A → ℝ) where
  toFun := shiftField z
  invFun := shiftField (-z)
  left_inv f := by funext x i; simp [shiftField,add_assoc]
  right_inv f := by funext x i; simp [shiftField,add_assoc]
  measurable_toFun := measurable_pi_iff.mpr (fun x => measurable_pi_apply (x+z))
  measurable_invFun := measurable_pi_iff.mpr (fun x => measurable_pi_apply (x + -z))

theorem singlePlayer_total_shift (q : A → X) (g : X → A → ℝ) (z x : X)
    (rule : Rule) (n : ℕ) :
    (singlePlayerGame q (shiftField z g)).total rule n x =
      (singlePlayerGame q g).total rule n (x+z) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change (singlePlayerGame q (shiftField z g)).T rule
      ((singlePlayerGame q (shiftField z g)).total rule n) x =
      (singlePlayerGame q g).T rule ((singlePlayerGame q g).total rule n) (x+z)
    rw [singlePlayer_T,singlePlayer_T]
    congr 1
    funext i
    simp only [shiftField,ih]
    rw [show x+q i+z=x+z+q i by abel]

def onePlayerLimit (q : A → X) (rule : Rule) (g : X → A → ℝ) (x : X) : ℝ :=
  limUnder atTop (fun n : ℕ => (singlePlayerGame q g).average rule n x)

theorem onePlayerLimit_shift (q : A → X) (rule : Rule) (g : X → A → ℝ) (x z : X) :
    onePlayerLimit q rule (shiftField z g) x = onePlayerLimit q rule g (x+z) := by
  unfold onePlayerLimit Game.average
  simp only [singlePlayer_total_shift]

theorem origin_limit_ae (μ : Measure (X → A → ℝ)) [IsProbabilityMeasure μ]
    (q : A → X) (hmove : ∃ i, q i≠0) (rule : Rule)
    {B : ℝ} (hB : 0≤B) (hpay : ∀ᵐ g ∂μ, ∀ x i, 0≤g x i∧g x i≤B)
    (hstat : ∀ z, MeasurePreserving (shiftField z) μ μ)
    (hX14 : X14Subadditive μ) :
    ∀ᵐ g ∂μ, Tendsto (fun n => (singlePlayerGame q g).average rule n 0) atTop
      (𝓝 (onePlayerLimit q rule g 0)) := by
  have hseg (s : Multiset A) :
      ∀ᵐ g ∂μ, templateDisplacement q s≠0 →
        Tendsto (segmentAverage q g 0 s) atTop (𝓝 (limUnder atTop (segmentAverage q g 0 s))) := by
    by_cases hs : templateDisplacement q s=0
    · exact Eventually.of_forall fun _ h => False.elim (h hs)
    obtain ⟨v,hv⟩ := segment_limit_ae μ q s hs hB hpay (hstat _) hX14
    filter_upwards [hv] with g hg
    intro _
    exact tendsto_nhds_limUnder ⟨v g,hg⟩
  have hall := ae_all_iff.mpr hseg
  filter_upwards [hall,hpay] with g hg hb
  have h := onePlayer_limit_from_segments q g hB hb hmove rule 0
    (fun s => limUnder atTop (segmentAverage q g 0 s)) hg
  exact tendsto_nhds_limUnder ⟨_,h⟩

theorem all_start_limit_ae (μ : Measure (X → A → ℝ)) [IsProbabilityMeasure μ]
    (q : A → X) (hmove : ∃ i, q i≠0) (rule : Rule)
    {B : ℝ} (hB : 0≤B) (hpay : ∀ᵐ g ∂μ, ∀ x i, 0≤g x i∧g x i≤B)
    (hstat : ∀ z, MeasurePreserving (shiftField z) μ μ)
    (hX14 : X14Subadditive μ) :
    ∀ᵐ g ∂μ, ∀ x, Tendsto (fun n => (singlePlayerGame q g).average rule n x) atTop
      (𝓝 (onePlayerLimit q rule g x)) := by
  apply ae_all_iff.mpr
  intro x
  have h := (hstat x).quasiMeasurePreserving.ae (origin_limit_ae μ q hmove rule hB hpay hstat hX14)
  filter_upwards [h] with g hg
  simpa only [Game.average,singlePlayer_total_shift,onePlayerLimit_shift,zero_add] using hg

theorem onePlayer_average_range (q : A → X) (g : X → A → ℝ) (rule : Rule)
    {B : ℝ} (hB : 0≤B) (hb : ∀ x i, 0≤g x i∧g x i≤B) (x : X) (n : ℕ) :
    0≤(singlePlayerGame q g).average rule n x ∧ (singlePlayerGame q g).average rule n x≤B := by
  obtain ⟨w,hw,he⟩ := singlePlayer_total_attained q g rule n x
  have h := pathReward_bound q g hb x w
  rw [hw,he] at h
  unfold Game.average
  by_cases hz : n=0
  · simp [hz,hB]
  · have hn : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    exact ⟨div_nonneg h.1 hn.le,(div_le_iff₀ hn).mpr h.2⟩

/-- Prepending an allowed move gives the one-sided order on the limits at
the two sites, whenever both limits exist. -/
theorem onePlayer_limit_order (q : A → X) (g : X → A → ℝ) (rule : Rule)
    {B : ℝ} (hb : ∀ x i, 0≤g x i∧g x i≤B) (x : X) (i : A)
    (hx : Tendsto (fun n => (singlePlayerGame q g).average rule n x) atTop (𝓝 (onePlayerLimit q rule g x)))
    (hy : Tendsto (fun n => (singlePlayerGame q g).average rule n (x+q i)) atTop
      (𝓝 (onePlayerLimit q rule g (x+q i)))) :
    onePlayerLimit q rule g (x+q i) ≤ onePlayerLimit q rule g x := by
  let G := singlePlayerGame q g
  have htotal (n : ℕ) : G.total rule n (x+q i) ≤ G.total rule (n+1) x := by
    change G.total rule n (x+q i) ≤ G.T rule (G.total rule n) x
    rw [singlePlayer_T]
    exact (le_add_of_nonneg_left (hb x i).1).trans
      (le_finiteMax (fun i => g x i+G.total rule n (x+q i)) i)
  have hage (n : ℕ) := G.total_age_bound rule
    (M := B) (fun x i j => by
      change |g x i| ≤ B
      rw [abs_of_nonneg (hb x i).1]
      exact (hb x i).2) n 1 x
  have hBdiv : Tendsto (fun n : ℕ => B/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim := hx.add hBdiv
  have h := le_of_tendsto_of_tendsto hy hlim
    (by filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : (0:ℝ)<n := by exact_mod_cast hn
        change G.average rule n (x+q i) ≤ G.average rule n x+B/(n:ℝ)
        unfold Game.average
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by have h := (abs_le.mp (hage n)).2; norm_num at h; linarith [htotal n]) hn'.le)
  simpa using h

/-- Stationarity identifies the limits across each single move, since the
ordered bounded limiting variables have the same distribution. -/
theorem onePlayer_limits_equal_moves (μ : Measure (X → A → ℝ)) [IsProbabilityMeasure μ]
    (q : A → X) (rule : Rule) {B : ℝ} (hB : 0≤B)
    (hpay : ∀ᵐ g ∂μ, ∀ x i, 0≤g x i∧g x i≤B)
    (hstat : ∀ z, MeasurePreserving (shiftField z) μ μ)
    (hconv : ∀ᵐ g ∂μ, ∀ x, Tendsto (fun n => (singlePlayerGame q g).average rule n x) atTop
      (𝓝 (onePlayerLimit q rule g x))) :
    ∀ᵐ g ∂μ, ∀ x i, onePlayerLimit q rule g (x+q i)=onePlayerLimit q rule g x := by
  have hm (x : X) : AEMeasurable (fun g => onePlayerLimit q rule g x) μ := by
    apply aemeasurable_of_tendsto_metrizable_ae' (f := fun n g => (singlePlayerGame q g).average rule n x)
    · intro n
      exact ((measurable_evaluation (I := A) (J := Unit) (fun x i j => x+q i)
        (fun (g : X → A → ℝ) x i (_ : Unit) => g x i) (by fun_prop) rule 1 1 n x).div_const (n:ℝ)).aemeasurable
    · exact hconv.mono fun g hg => hg x
  have hbound (x : X) : ∀ᵐ g ∂μ, onePlayerLimit q rule g x∈Set.Icc 0 B := by
    filter_upwards [hpay,hconv] with g hb hg
    exact ⟨ge_of_tendsto (hg x) (Eventually.of_forall fun n =>
      (onePlayer_average_range q g rule hB hb x n).1),
      le_of_tendsto (hg x) (Eventually.of_forall fun n =>
      (onePlayer_average_range q g rule hB hb x n).2)⟩
  have hi (x : X) : Integrable (fun g => onePlayerLimit q rule g x) μ :=
    Integrable.of_mem_Icc _ _ (hm x) (hbound x)
  apply ae_all_iff.mpr
  intro x
  apply ae_all_iff.mpr
  intro i
  have he : (∫ g, onePlayerLimit q rule g (x+q i) ∂μ) =
      ∫ g, onePlayerLimit q rule g x ∂μ := by
    have hpres : MeasurePreserving (shiftFieldEquiv (q i)) μ μ := hstat (q i)
    change (∫ g, onePlayerLimit q rule g (x+q i) ∂μ) = _
    simp_rw [← onePlayerLimit_shift q rule _ x (q i)]
    exact hpres.integral_comp' (fun g => onePlayerLimit q rule g x)
  have horder : ∀ᵐ g ∂μ, onePlayerLimit q rule g (x+q i) ≤ onePlayerLimit q rule g x := by
    filter_upwards [hpay,hconv] with g hb hg
    exact onePlayer_limit_order q g rule hb x i (hg x) (hg (x+q i))
  exact (integral_eq_iff_of_ae_le (hi (x+q i)) (hi x) horder).mp he

end
end FiniteRange.Games
