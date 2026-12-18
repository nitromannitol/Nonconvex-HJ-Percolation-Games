import FiniteRange.Games.FairPolicyGuarantee
import FiniteRange.Games.AverageValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! L7: the expected lower and upper limits of actual fair-coin path
averages each have the common deterministic saddle value. -/

open MeasureTheory Filter Topology

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

def playAverage (max : MaxPolicy I J) (min : MinPolicy I J) (x : X) (n : ℕ) (ω : CoinPath) : ℝ :=
  G.playTotal max min x n ω/n

theorem playReward_measurable (max : MaxPolicy I J) (min : MinPolicy I J) (x : X) (n : ℕ) :
    Measurable (G.playReward max min x n) := by
  let F : (Fin (n+1)→Bool)→ℝ := fun z =>
    let h := playHistory max min n (fun i => z i.castSucc)
    let t := policyTurn max min h (z (Fin.last n))
    G.reward (G.historySite x h) t.2.1 t.2.2
  have hF : Measurable F := measurable_of_countable _
  exact hF.comp (coinPrefix_measurable (n+1))

theorem playAverage_measurable (max : MaxPolicy I J) (min : MinPolicy I J) (x : X) (n : ℕ) :
    Measurable (G.playAverage max min x n) := by
  unfold playAverage playTotal
  exact (Finset.measurable_sum _ (fun k _ => G.playReward_measurable max min x k)).div_const _

theorem playAverage_bound (max : MaxPolicy I J) (min : MinPolicy I J) (x : X) {M : ℝ}
    (hM : 0≤M) (hpay : ∀ x i j, |G.reward x i j|≤M) (n : ℕ) (ω : CoinPath) :
    |G.playAverage max min x n ω|≤M := by
  by_cases hn : n=0
  · simp [hn,playAverage,playTotal,hM]
  have hn' : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold playAverage playTotal
  rw [abs_div,abs_of_pos hn',div_le_iff₀ hn']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑ _k∈Finset.range n,M := Finset.sum_le_sum (fun k _ => hpay _ _ _)
    _=_ := by simp; ring

theorem fair_expected_limit_values (origin : X) {M h D : ℝ} (hM : 0≤M) (hh : |h|≤M)
    (hD : ∀ x i j, dist (G.next x i j) x≤D) (hpay : ∀ x i j, |G.reward x i j|≤M)
    (hlim : ∀ ε>0, ∃ T : ℕ, ∀ t≥T, ∀ x, dist x origin≤D*t →
      |G.total .fair (shortBlockLength t) x-h*(shortBlockLength t)|≤ε*shortBlockLength t) :
    ((⨆ max : MaxPolicy I J, ⨅ min : MinPolicy I J,
      ∫ ω, liminf (fun n => G.playAverage max min origin n ω) atTop ∂fairCoinLaw)=h ∧
      (⨅ min : MinPolicy I J, ⨆ max : MaxPolicy I J,
      ∫ ω, liminf (fun n => G.playAverage max min origin n ω) atTop ∂fairCoinLaw)=h) ∧
    ((⨆ max : MaxPolicy I J, ⨅ min : MinPolicy I J,
      ∫ ω, limsup (fun n => G.playAverage max min origin n ω) atTop ∂fairCoinLaw)=h ∧
      (⨅ min : MinPolicy I J, ⨆ max : MaxPolicy I J,
      ∫ ω, limsup (fun n => G.playAverage max min origin n ω) atTop ∂fairCoinLaw)=h) := by
  obtain ⟨max,min,hmax,hmin⟩ := G.fair_short_policies origin hM hh hD hpay hlim
  let F := fun a b (ω : CoinPath) n => G.playAverage a b origin n ω
  have hl (a : MaxPolicy I J) (b : MinPolicy I J) (ω : CoinPath) :
      (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (F a b ω) :=
    isBoundedUnder_of_eventually_ge (a := -M) (Eventually.of_forall fun n =>
      (abs_le.mp (G.playAverage_bound a b origin hM hpay n ω)).1)
  have hu (a : MaxPolicy I J) (b : MinPolicy I J) (ω : CoinPath) :
      (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (F a b ω) :=
    isBoundedUnder_of_eventually_le (a := M) (Eventually.of_forall fun n =>
      (abs_le.mp (G.playAverage_bound a b origin hM hpay n ω)).2)
  have hle (a : MaxPolicy I J) (b : MinPolicy I J) (ω : CoinPath) :
      liminf (F a b ω) atTop≤limsup (F a b ω) atTop := liminf_le_limsup (hu a b ω) (hl a b ω)
  have hb₁ (a : MaxPolicy I J) (b : MinPolicy I J) (ω : CoinPath) : |liminf (F a b ω) atTop|≤M := by
    apply abs_le.mpr
    exact ⟨le_liminf_of_le (hu a b ω).isCoboundedUnder_ge (Eventually.of_forall fun n => (abs_le.mp (G.playAverage_bound a b origin hM hpay n ω)).1),
      (hle a b ω).trans (limsup_le_of_le (hl a b ω).isCoboundedUnder_le
        (Eventually.of_forall fun n => (abs_le.mp (G.playAverage_bound a b origin hM hpay n ω)).2))⟩
  have hb₂ (a : MaxPolicy I J) (b : MinPolicy I J) (ω : CoinPath) : |limsup (F a b ω) atTop|≤M := by
    apply abs_le.mpr
    exact ⟨(le_liminf_of_le (hu a b ω).isCoboundedUnder_ge
      (Eventually.of_forall fun n => (abs_le.mp (G.playAverage_bound a b origin hM hpay n ω)).1)).trans (hle a b ω),
      limsup_le_of_le (hl a b ω).isCoboundedUnder_le
        (Eventually.of_forall fun n => (abs_le.mp (G.playAverage_bound a b origin hM hpay n ω)).2)⟩
  let L := fun a b => ∫ ω, liminf (F a b ω) atTop ∂fairCoinLaw
  let U := fun a b => ∫ ω, limsup (F a b ω) atTop ∂fairCoinLaw
  have hiL (a : MaxPolicy I J) (b : MinPolicy I J) : Integrable (fun ω => liminf (F a b ω) atTop) fairCoinLaw :=
    Integrable.of_mem_Icc _ _ (Measurable.liminf (fun n => G.playAverage_measurable a b origin n)).aemeasurable
      (Eventually.of_forall fun ω => abs_le.mp (hb₁ a b ω))
  have hiU (a : MaxPolicy I J) (b : MinPolicy I J) : Integrable (fun ω => limsup (F a b ω) atTop) fairCoinLaw :=
    Integrable.of_mem_Icc _ _ (Measurable.limsup (fun n => G.playAverage_measurable a b origin n)).aemeasurable
      (Eventually.of_forall fun ω => abs_le.mp (hb₂ a b ω))
  have hLU (a : MaxPolicy I J) (b : MinPolicy I J) : L a b≤U a b :=
    integral_mono_ae (hiL a b) (hiU a b) (Eventually.of_forall (hle a b))
  have hL (a : MaxPolicy I J) (b : MinPolicy I J) : |L a b|≤M := by
    simpa [L,Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
      (μ := fairCoinLaw) (f := fun ω => liminf (F a b ω) atTop)
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hb₁ a b ω)
  have hU (a : MaxPolicy I J) (b : MinPolicy I J) : |U a b|≤M := by
    simpa [U,Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
      (μ := fairCoinLaw) (f := fun ω => limsup (F a b ω) atTop)
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hb₂ a b ω)
  have hmax' (b : MinPolicy I J) : h≤L max b := by
    have hAE : ∀ᵐ ω ∂fairCoinLaw, h≤liminf (F max b ω) atTop := by
      filter_upwards [hmax b] with ω hω
      apply (le_liminf_iff (hu max b ω).isCoboundedUnder_ge (hl max b ω)).mpr
      intro a ha
      obtain ⟨N,hN⟩ := hω ((h-a)/2) (by linarith)
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (show a<h-(h-a)/2 by linarith).trans_le (hN n hn)
    have h := integral_mono_ae (integrable_const h) (hiL max b) hAE
    simpa [L] using h
  have hmin' (a : MaxPolicy I J) : U a min≤h := by
    have hAE : ∀ᵐ ω ∂fairCoinLaw, limsup (F a min ω) atTop≤h := by
      filter_upwards [hmin a] with ω hω
      apply (limsup_le_iff (hl a min ω).isCoboundedUnder_le (hu a min ω)).mpr
      intro b hb
      obtain ⟨N,hN⟩ := hω ((b-h)/2) (by linarith)
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (hN n hn).trans_lt (by linarith)
    have h := integral_mono_ae (hiU a min) (integrable_const h) hAE
    simpa [U] using h
  letI : Nonempty (MaxPolicy I J) := ⟨max⟩
  letI : Nonempty (MinPolicy I J) := ⟨min⟩
  exact ⟨bounded_saddle_values L M h hL max min hmax' (fun a => (hLU a min).trans (hmin' a)),
    bounded_saddle_values U M h hU max min (fun b => (hmax' b).trans (hLU max b)) hmin'⟩

end Game
end
end FiniteRange.Games
