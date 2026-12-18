import FiniteRange.Games.OnePlayerFiniteRange
import FiniteRange.Games.SingletonComparison
import FiniteRange.Games.FieldTransform
import FiniteRange.Games.Tilt

/-! O2: reduce any tilted bounded game with a singleton Min action
set to the checked nonnegative active-player model by adding a
deterministic constant. The actual finite-horizon values differ by that
constant. The reflected game handles singleton Max. -/

open MeasureTheory Filter Topology

namespace FiniteRange.Games

noncomputable section

universe u v

variable {Ω : Type*} {I : Type u} {J : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}

def singletonShift (q : I → J → Site d) (j₀ : J) (M : ℝ) (p : Space d) : ℝ :=
  M+1+∑ i : I, |linearPotential p (q i j₀)|

def singletonPositiveField (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (j₀ : J) (M : ℝ) (p : Space d) : Ω → Site d → I → ℝ :=
  fun ω x i => g ω x i j₀-linearPotential p (q i j₀)+singletonShift q j₀ M p

theorem singletonShift_pos (q : I → J → Site d) (j₀ : J) {M : ℝ} (hM : 0≤M) (p : Space d) :
    0<singletonShift q j₀ M p := by
  unfold singletonShift
  positivity

theorem singletonPositiveField_range (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (j₀ : J) {M : ℝ} (hM : 0≤M) (p : Space d) (ω : Ω)
    (hb : ∀ x i j, |g ω x i j|≤M) (x : Site d) (i : I) :
    0≤singletonPositiveField q g j₀ M p ω x i∧
      singletonPositiveField q g j₀ M p ω x i≤2*singletonShift q j₀ M p := by
  have hsum := Finset.single_le_sum (f := fun i : I => |linearPotential p (q i j₀)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  dsimp [singletonPositiveField,singletonShift]
  constructor <;> linarith [(abs_le.mp (hb x i j₀)).1,(abs_le.mp (hb x i j₀)).2,
    le_abs_self (linearPotential p (q i j₀)),neg_le_abs (linearPotential p (q i j₀))]

theorem max_singleton_horizon [Subsingleton J] (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (j₀ : J) (hmove : ∃ i, q i j₀≠0) {M : ℝ} (hM : 0≤M)
    (hg : Measurable g) (hs : Stationary μ g)
    (hd : FiniteRangeDependence (fun y z => dist (embed y) (embed z)) μ g)
    (hb : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M) (p : Space d) (rule : Rule)
    (hX14 : X14Subadditive (μ.map (singletonPositiveField q g j₀ M p))) (hX15 : X15SelfBounding.{0,u} μ) :
    ∃ h : ℝ,
      (∀ ε>0, ∃ c C : ℝ, 0<c∧0<C∧∀ᶠ n : ℕ in atTop, ∀ x : Site d,
        μ.real {ω | ε< |(sampleGame q g ω p).average rule n x-h|}≤C*Real.exp (-c*n)) ∧
      (∀ᵐ ω ∂μ, ∀ D : ℕ, ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ x : Site d,
        dist (embed x) 0≤D*n → |(sampleGame q g ω p).average rule n x-h|≤ε) := by
  let C := singletonShift q j₀ M p
  let f : SiteVector I J → SiteVector I Unit := fun pay i _ => pay i j₀-linearPotential p (q i j₀)+C
  have hf : Measurable f := measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun _ =>
    (((measurable_pi_apply j₀).comp (measurable_pi_apply i)).sub_const _).add_const _
  let F := singletonPositiveField q g j₀ M p
  have hFm : Measurable F := measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun i =>
    (((measurable_pi_apply j₀).comp ((measurable_pi_apply i).comp ((measurable_pi_apply x).comp hg))).sub_const _).add_const _
  have hstat : Stationary μ (fun ω x i (_ : Unit) => F ω x i) :=
    transformField_stationary f hf g hg hs
  have hdep : FiniteRangeDependence (fun y z => dist (embed y) (embed z)) μ (fun ω x i (_ : Unit) => F ω x i) :=
    transformField_finiteRange f hf g _ hd
  have hC : 0<C := singletonShift_pos q j₀ hM p
  have hFpay : ∀ᵐ ω ∂μ, ∀ x i, 0≤F ω x i∧F ω x i≤2*C :=
    hb.mono fun ω hω x i => singletonPositiveField_range q g j₀ hM p ω hω x i
  obtain ⟨v,hv,hvB,ht,ha⟩ := onePlayer_finiteRange_horizon (fun i => q i j₀) hmove F hFm
    hstat hdep (show 0<2*C by positivity) hFpay hX14 hX15 rule
  let h := v-C
  have he (ω : Ω) (n : ℕ) (hn : 0<n) (x : Site d) :
      (singlePlayerGame (fun i => q i j₀) (F ω)).average rule n x-v=
      (sampleGame q g ω p).average rule n x-h := by
    let G := singlePlayerGame (fun i => q i j₀) (fun x i => g ω x i j₀-linearPotential p (q i j₀))
    let H := singlePlayerGame (fun i => q i j₀) (F ω)
    have hshift := Game.average_add_payment G H C (fun _ _ _ => rfl) (fun _ _ _ => rfl) rule hn x
    have he := singleton_average q (fun x i j => g ω x i j-linearPotential p (q i j)) j₀ rule n x
    change (sampleGame q g ω p).average rule n x=G.average rule n x at he
    change H.average rule n x-v=(sampleGame q g ω p).average rule n x-h
    rw [hshift,he]
    dsimp [h]
    ring
  refine ⟨h,?_,?_⟩
  · intro ε hε
    obtain ⟨c,K,hc,hK,ht'⟩ := ht ε hε
    refine ⟨c,K,hc,hK,?_⟩
    filter_upwards [ht',eventually_ge_atTop 1] with n hn hn' x
    simpa only [he _ n (by omega) x] using hn x
  · filter_upwards [ha] with ω hw D ε hε
    obtain ⟨N,hN⟩ := hw D ε hε
    refine ⟨max N 1,?_⟩
    intro n hn x hx
    simpa only [he _ n (by omega) x] using hN n (by omega) x hx

end
end FiniteRange.Games
