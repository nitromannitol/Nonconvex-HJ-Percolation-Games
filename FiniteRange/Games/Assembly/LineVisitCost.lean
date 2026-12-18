import FiniteRange.Games.Assembly.VisitResolvent
import FiniteRange.Games.Assembly.LineOrientation
import FiniteRange.Games.Assembly.LineExtensionCost

/-! L1. Stationary integrable visit costs imply the actual one-sided
resolvent comparison. The costs may be sampled on an extension. -/
open Filter MeasureTheory Set
namespace FiniteRange.Games
noncomputable section
variable {I J Ω Ω' : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem line_visit_resolvent_cost (q : I→J→ℤ) (g : PayoffField ℤ I J) (rule : Rule)
    {M : ℝ} (hM : 0≤M) (hpay : ∀ x i j, |g x i j|≤M)
    (x m : ℤ) (J₀ : ℝ)
    (hv : (latticeGame q g).ForcesMinVisit rule x (x+m) J₀ ∨
      (latticeGame q g).ForcesMaxVisit rule (x+m) x J₀) :
    ∀ δ>0, (latticeGame q g).resolvent rule δ x-
      (latticeGame q g).resolvent rule δ (x+m)≤2*M*J₀ := by
  intro δ hδ
  rcases hv with hv|hv
  · exact (latticeGame q g).resolvent_steer_min_of_visit rule hδ hM hpay hv.visitBound
  · exact (latticeGame q g).resolvent_steer_max_of_visit rule hδ hM hpay hv.reflect.visitBound

omit [IsProbabilityMeasure ν] in
theorem line_visit_cost_extension (π : Ω→Ω') (hπ : MeasurePreserving π μ ν)
    (q : I→J→ℤ) (g : Ω'→PayoffField ℤ I J) (rule : Rule)
    {M : ℝ} (hM : 0≤M) (hg : Measurable g)
    (hpay : ∀ᵐ ω ∂ν, ∀ x i j, |g ω x i j|≤M)
    (T : Ω≃ᵐΩ) (hT : MeasurePreserving T μ μ) {m : ℤ} (hm : 0<m)
    (J₀ : Ω→ℤ→ℝ) (hJ : ∀ᵐ ω ∂μ, ∀ x, 0≤J₀ ω x)
    (hstat : ∀ᵐ ω ∂μ, ∀ x, J₀ (T ω) x=J₀ ω (x+m))
    (hJi : ∀ x, 0≤x → x<m → Integrable (fun ω => J₀ ω x) μ)
    (hv : ∀ᵐ ω ∂μ, ∀ x,
      (latticeGame q (g (π ω))).ForcesMinVisit rule x (x+m) (J₀ ω x) ∨
      (latticeGame q (g (π ω))).ForcesMaxVisit rule (x+m) x (J₀ ω x)) :
    0<ν {ω | ∃ δ>0, ∃ K : ℤ→ℝ, (∀ x, 0≤K x) ∧
      (∀ θ : ℚ, 0<θ → (θ:ℝ)<δ → ∀ x,
        (latticeGame q (g ω)).resolvent rule θ x-
        (latticeGame q (g ω)).resolvent rule θ (x+m)≤K x) ∧
      ∃ B≥(0:ℝ), ∃ᶠ R : ℕ in atTop,
        (∑ k∈Finset.Icc (-(R:ℤ)) (R:ℤ), K k)≤B*((R:ℝ)+1)} := by
  let F := fun (θ : ℚ) ω => (latticeGame q (g ω)).resolvent rule θ
  let K := fun ω x => 2*M*J₀ ω x
  have hK : ∀ᵐ ω ∂μ, ∀ x, 0≤K ω x :=
    hJ.mono fun _ hw x => mul_nonneg (by positivity) (hw x)
  have hKs : ∀ᵐ ω ∂μ, ∀ x, K (T ω) x=K ω (x+m) :=
    hstat.mono fun _ hw x => by dsimp [K]; rw [hw x]
  have hKi (x : ℤ) (hx : 0≤x) (hx' : x<m) :
      Integrable (fun ω => K ω x) μ := (hJi x hx hx').const_mul (2*M)
  obtain ⟨hi,B,hB,hmean⟩ := line_cost_uniform_means T hT hm K hKs hKi
  have hlower := line_uniform_cost_lower_means K hi hK hB hmean
  have hmes : ∀ θ : ℚ, 0<θ → ∀ x, AEMeasurable (fun ω => F θ ω x) ν := by
    intro θ hθ x
    have hθ' : 0<(θ:ℝ) := by exact_mod_cast hθ
    let rate := (θ:ℝ)/(1+θ)
    have hr : 0<rate := by dsimp [rate]; positivity
    have hr' : rate≤1 := (div_le_iff₀ (by positivity : 0<(1+(θ:ℝ)))).mpr
      (by linarith only [hθ'])
    exact (aemeasurable_discountValue (fun x i j => x+q i j) g ν hg rule hr hr' hM hpay x).div_const _
  have hbound : ∀ᵐ ω ∂ν, ∀ θ : ℚ, 0<θ → ∀ x, |(θ:ℝ)*F θ ω x|≤M := by
    filter_upwards [hpay] with ω hw θ hθ x
    have ht : 0<(θ:ℝ) := by exact_mod_cast hθ
    rw [show (θ:ℝ)*F θ ω x=(latticeGame q (g ω)).discountValue rule ((θ:ℝ)/(1+θ)) x from
      Game.resolvent_normalized _ _ ht _]
    exact (latticeGame q (g ω)).discountValue_bound rule (by positivity)
      ((div_le_iff₀ (by positivity : 0<1+(θ:ℝ))).mpr (by linarith)) hM hw x
  have hc : ∀ᵐ ω ∂μ, ∃ δ>0, ∀ θ : ℚ, 0<θ → (θ:ℝ)<δ → ∀ x,
      F θ (π ω) x-F θ (π ω) (x+m)≤K ω x := by
    filter_upwards [hπ.quasiMeasurePreserving.ae hpay,hv] with ω hw hs
    exact ⟨1,zero_lt_one,fun θ hθ _ x =>
      line_visit_resolvent_cost q (g (π ω)) rule hM hw x m (J₀ ω x) (hs x) θ (by exact_mod_cast hθ)⟩
  exact line_positive_means_on_field_law π hπ F m hM hmes hbound K hK hlower hc

end
end FiniteRange.Games
