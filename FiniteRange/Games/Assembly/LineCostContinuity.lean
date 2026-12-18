import FiniteRange.Games.Assembly.LineRootLaw
import FiniteRange.Games.Continuity
import Mathlib.Data.Rat.Cast.Order

/-! L1/L2. The real positive-rate resolvent is continuous; thus an
inequality on rational rates controls every sufficiently small real
rate with the same cost. -/
open Filter Topology Set Metric MeasureTheory
namespace FiniteRange.Games
noncomputable section

namespace Game
variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem resolvent_continuousOn (G : Game X I J) (rule : Rule) {M : ℝ} (hM : 0≤M)
    (hpay : ∀ x i j, |G.reward x i j|≤M) (x : X) :
    ContinuousOn (fun δ : ℝ => G.resolvent rule δ x) (Ioi 0) := by
  have hr : ContinuousOn (fun δ : ℝ => δ/(1+δ)) (Ioi 0) :=
    continuous_id.continuousOn.div (continuous_const.add continuous_id).continuousOn
      (fun δ hδ => ne_of_gt (by linarith only [mem_Ioi.mp hδ] : 0<1+δ))
  have hmap : MapsTo (fun δ : ℝ => δ/(1+δ)) (Ioi 0) (Ioc 0 1) := by
    intro δ hδ
    have hh := mem_Ioi.mp hδ
    exact ⟨by positivity,(div_le_iff₀ (by positivity : 0<1+δ)).mpr (by linarith)⟩
  have hc := (G.discountValue_continuousOn rule hM hpay x).comp hr hmap
  exact hc.div continuous_id.continuousOn (fun δ hδ => ne_of_gt (mem_Ioi.mp hδ))

theorem resolvent_rational_cost (G : Game X I J) (rule : Rule) {M : ℝ} (hM : 0≤M)
    (hpay : ∀ x i j, |G.reward x i j|≤M) (x y : X) (K δ₀ : ℝ)
    (hcost : ∀ θ : ℚ, 0<θ → (θ:ℝ)<δ₀ →
      G.resolvent rule θ x-G.resolvent rule θ y≤K)
    {δ : ℝ} (hδ : 0<δ) (hδ₀ : δ<δ₀) :
    G.resolvent rule δ x-G.resolvent rule δ y≤K := by
  let f := fun r : ℝ => G.resolvent rule r x-G.resolvent rule r y
  have hf : ContinuousAt f δ := ((G.resolvent_continuousOn rule hM hpay x).sub
    (G.resolvent_continuousOn rule hM hpay y)).continuousAt (Ioi_mem_nhds hδ)
  by_contra! hbad
  have hh : ∀ᶠ r in 𝓝 δ, K < f r := hf.eventually (lt_mem_nhds hbad)
  obtain ⟨s,hs,hnear⟩ := Metric.eventually_nhds_iff.mp hh
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show max 0 (δ-s)<δ by
    exact max_lt hδ (sub_lt_self δ hs))
  have hr0 : 0<r := by exact_mod_cast (le_max_left 0 (δ-s) |>.trans_lt hr)
  have hrnear : dist (r:ℝ) δ<s := by
    rw [Real.dist_eq,abs_of_nonpos (by linarith only [hr'])]
    linarith only [(le_max_right 0 (δ-s)).trans_lt hr]
  exact (not_le.mpr (hnear hrnear)) (hcost r hr0 (hr'.trans hδ₀))

end Game

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

omit [IsProbabilityMeasure μ] in
/-- The actual line resolvent family has all the rational measurability
and stationarity properties needed by the mark and threshold lemmas. -/
theorem line_resolvent_family (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (rule : Rule)
    (shift : ℤ→Ω→Ω) {M : ℝ} (hM : 0≤M)
    (hg : Measurable g) (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    (hstatG : ∀ᵐ ω ∂μ, ∀ k x i j, g (shift k ω) x i j=g ω (x+k) i j) :
    let F := fun (θ : ℚ) ω => (latticeGame q (g ω)).resolvent rule θ
    (∀ θ : ℚ, 0<θ → ∀ x, AEMeasurable (fun ω => F θ ω x) μ) ∧
    (∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ k x, F θ (shift k ω) x=F θ ω (x+k)) ∧
    (∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ x, |(θ:ℝ)*F θ ω x|≤M) := by
  let F := fun (θ : ℚ) ω => (latticeGame q (g ω)).resolvent rule θ
  have hF (θ : ℚ) (hθ : 0<θ) (x : ℤ) : AEMeasurable (fun ω => F θ ω x) μ := by
    have hθ' : 0<(θ:ℝ) := by exact_mod_cast hθ
    let rate := (θ:ℝ)/(1+θ)
    have hr : 0<rate := by dsimp [rate]; positivity
    have hr' : rate≤1 := (div_le_iff₀ (by positivity : 0<(1+(θ:ℝ)))).mpr
      (by linarith only [hθ'])
    exact (aemeasurable_discountValue (fun x i j => x+q i j) g μ hg rule hr hr' hM hpay x).div_const _
  have hFstat : ∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ k x, F θ (shift k ω) x=F θ ω (x+k) := by
    filter_upwards [hstatG] with ω hω θ hθ k x
    have he : g (shift k ω)=fun x => g ω (x+k) := by
      funext x i j
      exact hω k x i j
    dsimp [F]
    rw [he,lattice_shift_resolvent]
  have hbound : ∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ x, |(θ:ℝ)*F θ ω x|≤M := by
    filter_upwards [hpay] with ω hw θ hθ x
    have hθ' : 0<(θ:ℝ) := by exact_mod_cast hθ
    let rate := (θ:ℝ)/(1+θ)
    have hr : 0<rate := by dsimp [rate]; positivity
    have hr' : rate≤1 := (div_le_iff₀ (by positivity : 0<(1+(θ:ℝ)))).mpr
      (by linarith only [hθ'])
    have he : (θ:ℝ)*F θ ω x=(latticeGame q (g ω)).discountValue rule rate x := by
      dsimp [F,Game.resolvent,rate]
      field_simp [hθ'.ne']
    rw [he]
    exact (latticeGame q (g ω)).discountValue_bound rule hr hr' hM hw x
  exact ⟨hF,hFstat,hbound⟩

end
end FiniteRange.Games
