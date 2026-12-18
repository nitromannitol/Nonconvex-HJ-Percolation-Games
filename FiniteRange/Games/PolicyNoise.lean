import FiniteRange.Games.CoinPlay
import FiniteRange.Games.AdaptedConcentration

/-! L7: the actual per-turn payment plus a time-dependent continuation
has a centered fair-coin error. These errors are bounded adapted
increments, even against an arbitrary observed-history opponent. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

def playPotentialMean (max : MaxPolicy I J) (min : MinPolicy I J) (x : X)
    (F : ℕ→X→ℝ) (n : ℕ) (b : Fin n→Bool) : ℝ :=
  (G.playPotentialStep max min x F n (b,true)+G.playPotentialStep max min x F n (b,false))/2

def playNoise (max : MaxPolicy I J) (min : MinPolicy I J) (x : X)
    (F : ℕ→X→ℝ) (n : ℕ) (ω : CoinPath) : ℝ :=
  G.playPotentialStep max min x F n (coinPrefix n ω,ω n)-G.playPotentialMean max min x F n (coinPrefix n ω)

theorem playPotentialStep_bound (max : MaxPolicy I J) (min : MinPolicy I J) (x : X)
    (F : ℕ→X→ℝ) {M : ℝ} (hpay : ∀ x i j, |G.reward x i j|≤M)
    (B : ℕ→ℝ) (hF : ∀ t x, |F t x|≤B t) (n : ℕ) (z : (Fin n→Bool)×Bool) :
    |G.playPotentialStep max min x F n z|≤M+B (n+1) := by
  unfold playPotentialStep
  exact (abs_add_le _ _).trans (add_le_add (hpay _ _ _) (hF _ _))

theorem playNoise_bound (max : MaxPolicy I J) (min : MinPolicy I J) (x : X)
    (F : ℕ→X→ℝ) {M : ℝ} (hpay : ∀ x i j, |G.reward x i j|≤M)
    (B : ℕ→ℝ) (hF : ∀ t x, |F t x|≤B t) (n : ℕ) (ω : CoinPath) :
    |G.playNoise max min x F n ω|≤2*(M+B (n+1)) := by
  have hb := G.playPotentialStep_bound max min x F hpay B hF n
  unfold playNoise playPotentialMean
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
  have ht := abs_add_le (G.playPotentialStep max min x F n (coinPrefix n ω,true))
    (G.playPotentialStep max min x F n (coinPrefix n ω,false))
  linarith only [hb (coinPrefix n ω,ω n),hb (coinPrefix n ω,true),hb (coinPrefix n ω,false),ht]

theorem playNoise_stronglyMeasurable (max : MaxPolicy I J) (min : MinPolicy I J) (x : X)
    (F : ℕ→X→ℝ) (n : ℕ) : StronglyMeasurable[coinPast (n+1)] (G.playNoise max min x F n) := by
  let H : (Fin (n+1)→Bool)→ℝ := fun z =>
    G.playPotentialStep max min x F n (fun i => z i.castSucc,z (Fin.last n))-
    G.playPotentialMean max min x F n (fun i => z i.castSucc)
  have hH : Measurable H := measurable_of_countable _
  exact hH.stronglyMeasurable.comp_measurable (comap_measurable (coinPrefix (n+1)))

theorem playNoise_centered (max : MaxPolicy I J) (min : MinPolicy I J) (x : X)
    (F : ℕ→X→ℝ) {M : ℝ} (hM : 0≤M) (hpay : ∀ x i j, |G.reward x i j|≤M)
    (B : ℕ→ℝ) (hB : ∀ t, 0≤B t) (hF : ∀ t x, |F t x|≤B t) (n : ℕ) :
    fairCoinLaw[G.playNoise max min x F n | coinPast n]=ᵐ[fairCoinLaw] fun _ => 0 := by
  let f : (Fin n→Bool)×Bool→ℝ := fun z =>
    G.playPotentialStep max min x F n z-G.playPotentialMean max min x F n z.1
  have hf : Measurable f := measurable_of_countable _
  have hb (z : (Fin n→Bool)×Bool) : |f z|≤2*(M+B (n+1)) := by
    have hb := G.playPotentialStep_bound max min x F hpay B hF n
    unfold f playPotentialMean
    apply (abs_sub _ _).trans
    rw [abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    have ht := abs_add_le (G.playPotentialStep max min x F n (z.1,true))
      (G.playPotentialStep max min x F n (z.1,false))
    linarith only [hb z,hb (z.1,true),hb (z.1,false),ht]
  have hc := fair_coin_conditional_mean n f hf (show 0≤2*(M+B (n+1)) by linarith [hB (n+1)]) hb
  filter_upwards [hc] with ω hω
  change (fairCoinLaw[G.playNoise max min x F n | coinPast n]) ω=0
  change (fairCoinLaw[G.playNoise max min x F n | coinPast n]) ω=_ at hω
  rw [hω]
  unfold f playPotentialMean
  ring

theorem playNoise_subGaussian (max : MaxPolicy I J) (min : MinPolicy I J) (x : X)
    (F : ℕ→X→ℝ) {M : ℝ} (hM : 0≤M) (hpay : ∀ x i j, |G.reward x i j|≤M)
    (B : ℕ→ℝ) (hB : ∀ t, 0≤B t) (hF : ∀ t x, |F t x|≤B t) (N : ℕ)
    {L : ℝ} (hL : 0<L) (hL' : ∀ k<N, 2*(M+B (k+1))≤L) :
    HasSubgaussianMGF (fun ω => ∑ k∈Finset.range N, G.playNoise max min x F k ω)
      ⟨(N:ℝ)*L^2,by positivity⟩ fairCoinLaw := by
  have hm := G.playNoise_stronglyMeasurable max min x F
  have hi (k : ℕ) : Integrable (G.playNoise max min x F k) fairCoinLaw :=
    Integrable.of_mem_Icc _ _ ((hm k).mono (coinPast_le (k+1))).measurable.aemeasurable
      (Eventually.of_forall fun ω => abs_le.mp (G.playNoise_bound max min x F hpay B hF k ω))
  exact adapted_sum_subGaussian _ coinPast coinPast_le coinPast_mono hi hm
    (G.playNoise_centered max min x F hM hpay B hB hF) N hL
    (fun k hk => Eventually.of_forall fun ω => (G.playNoise_bound max min x F hpay B hF k ω).trans (hL' k hk))

theorem playMean_max (F : ℕ→X→ℝ) (x : X) (op : MinPolicy I J) (n : ℕ) (ω : CoinPath) :
    G.T .fair (F (n+1)) (G.playSite (G.timedMax F 0 x) op x n ω)≤
      G.playPotentialMean (G.timedMax F 0 x) op x F n (coinPrefix n ω) := by
  let h := playHistory (G.timedMax F 0 x) op n (coinPrefix n ω)
  let y := G.historySite x h
  let pay := fun i j => G.reward y i j+F (n+1) (G.next y i j)
  let i₁ := argmax (fun i => finiteMin (pay i))
  let i₂ := argmax (fun i => pay i (op.first h))
  have h₁ : maxFirstValue pay≤pay i₁ (op.answer h i₁) := finiteMin_le _ _
  have h₂ : minFirstValue pay≤pay i₂ (op.first h) := finiteMin_le _ _
  have hl : h.length=n := playHistory_length _ _ n _
  have hs : (G.timedMax F 0 x).first h=i₁ := by simp [timedMax,i₁,pay,y,hl]
  have ht : (G.timedMax F 0 x).answer h (op.first h)=i₂ := by simp [timedMax,i₂,pay,y,hl]
  change G.T .fair (F (n+1)) y≤G.playPotentialMean (G.timedMax F 0 x) op x F n (coinPrefix n ω)
  have hmean : G.playPotentialMean (G.timedMax F 0 x) op x F n (coinPrefix n ω)=
      (pay i₁ (op.answer h i₁)+pay i₂ (op.first h))/2 := by
    unfold playPotentialMean playPotentialStep
    change (G.reward y (policyTurn (G.timedMax F 0 x) op h true).2.1 (policyTurn (G.timedMax F 0 x) op h true).2.2+
      F (n+1) (G.next y (policyTurn (G.timedMax F 0 x) op h true).2.1 (policyTurn (G.timedMax F 0 x) op h true).2.2)+
      (G.reward y (policyTurn (G.timedMax F 0 x) op h false).2.1 (policyTurn (G.timedMax F 0 x) op h false).2.2+
      F (n+1) (G.next y (policyTurn (G.timedMax F 0 x) op h false).2.1 (policyTurn (G.timedMax F 0 x) op h false).2.2)))/2=_
    simp [policyTurn,hs,ht,pay]
  rw [hmean]
  simp only [Game.T,Game.bellman,one_mul,matrixValue]
  change (maxFirstValue pay+minFirstValue pay)/2≤_
  linarith only [h₁,h₂]

theorem playMean_min (F : ℕ→X→ℝ) (x : X) (op : MaxPolicy I J) (n : ℕ) (ω : CoinPath) :
    G.playPotentialMean op (G.timedMin F 0 x) x F n (coinPrefix n ω)≤
      G.T .fair (F (n+1)) (G.playSite op (G.timedMin F 0 x) x n ω) := by
  let h := playHistory op (G.timedMin F 0 x) n (coinPrefix n ω)
  let y := G.historySite x h
  let pay := fun i j => G.reward y i j+F (n+1) (G.next y i j)
  let j₁ := argmin (fun j => pay (op.first h) j)
  let j₂ := argmin (fun j => finiteMax (fun i => pay i j))
  have h₁ : pay (op.first h) j₁≤maxFirstValue pay := le_finiteMax (fun i => finiteMin (pay i)) (op.first h)
  have h₂ : pay (op.answer h j₂) j₂≤minFirstValue pay := le_finiteMax (fun i => pay i j₂) (op.answer h j₂)
  have hl : h.length=n := playHistory_length _ _ n _
  have hs : (G.timedMin F 0 x).first h=j₂ := by simp [timedMin,j₂,pay,y,hl]
  have ht : (G.timedMin F 0 x).answer h (op.first h)=j₁ := by simp [timedMin,j₁,pay,y,hl]
  have hmean : G.playPotentialMean op (G.timedMin F 0 x) x F n (coinPrefix n ω)=
      (pay (op.first h) j₁+pay (op.answer h j₂) j₂)/2 := by
    unfold playPotentialMean playPotentialStep
    change (G.reward y (policyTurn op (G.timedMin F 0 x) h true).2.1 (policyTurn op (G.timedMin F 0 x) h true).2.2+
      F (n+1) (G.next y (policyTurn op (G.timedMin F 0 x) h true).2.1 (policyTurn op (G.timedMin F 0 x) h true).2.2)+
      (G.reward y (policyTurn op (G.timedMin F 0 x) h false).2.1 (policyTurn op (G.timedMin F 0 x) h false).2.2+
      F (n+1) (G.next y (policyTurn op (G.timedMin F 0 x) h false).2.1 (policyTurn op (G.timedMin F 0 x) h false).2.2)))/2=_
    simp [policyTurn,hs,ht,pay]
  rw [hmean]
  simp only [Game.T,Game.bellman,one_mul,matrixValue]
  change _≤(maxFirstValue pay+minFirstValue pay)/2
  linarith only [h₁,h₂]

end Game
end
end FiniteRange.Games
