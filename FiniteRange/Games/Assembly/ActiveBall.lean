import FiniteRange.Games.Assembly.ActiveTangent
import FiniteRange.Shared.Convergence

/-! H3 and H11. The low-ball implication in contrapositive form
suffices on a dense set of slopes. All tests use the same translate. -/
open MeasureTheory Filter Set Metric
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [IsProbabilityMeasure μ] in
theorem hit_measurable (p : X →+ ℝ) (n : ℕ) (R : ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) (z : X) : MeasurableSet (m.hit p n R B z) := by
  have hu := (m.finite z R).measurableSet_biUnion
    (f := fun x => {ω | m.mean p n x ω ∈ B})
    (fun x _ => m.mean_measurable m.g m.measurable p n x hB)
  convert hu using 1
  ext ω
  simp [hit]

def LowBall (P : X →+ ℝ) : Prop :=
  ∀ h k : ℝ, h < k →
    (∀ w : ℝ, 0 < w → w ≤ 1 → ∀ᶠ z in (vanishing (atTop : Filter ℕ)).good μ,
      z.2 ∈ m.hit P z.1 (w*z.1) (Ici k) 0) →
    ∀ᶠ z in (vanishing (atTop : Filter ℕ)).good μ, ∀ x, dist x 0 ≤ z.1 → h ≤ m.mean P z.1 x z.2

variable [FiniteDimensional ℝ E]

theorem tangent_hit (pos : X →+ E) (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {M : ℝ} (hM : 0 ≤ M) (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    {r : TailKind} {p : E} (ht : Tangent (m.level pos r) p)
    {k : ℝ} (hk : k < m.level pos r p) (w : ℝ) (hw : 0 < w) (hw' : w ≤ 1) :
    ∀ᶠ z in (vanishing (atTop : Filter ℕ)).good μ, z.2 ∈ m.hit (projectedPotential pos p)
      z.1 (w*z.1) (Ici k) 0 := by
  let P := projectedPotential pos p
  rw [(vanishing (atTop : Filter ℕ)).eventually_iff μ
    (P := fun n ω => ω ∈ m.hit P n (w*n) (Ici k) 0)]
  intro π₀ hp
  by_contra hf
  have hπ := lt_min hp zero_lt_one
  apply m.tangent_no_low pos hdist hM hpay ht (sub_pos.mpr hk) hw hw' hπ (min_le_right _ _)
  rw [sub_sub_cancel]
  apply (show ∃ᶠ n : ℕ in atTop, ¬ μ.real (m.hit P n (w*n) (Ici k) 0)ᶜ < π₀ from
    not_eventually.mp hf).mono
  intro n hn
  rw [measureReal_compl (m.hit_measurable P n _ measurableSet_Ici 0),probReal_univ,not_lt] at hn
  linarith only [hn,min_le_left π₀ (1:ℝ)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] in
private theorem nearby (s : Set E) (p : E) (hp : p ∈ closure s)
    {a : ℝ} (ha : 0 < a) : ∃ q ∈ s, m.D*dist p q < a := by
  obtain ⟨q,hq,h⟩ := Metric.mem_closure_iff.mp hp (a/m.D) (div_pos ha m.pos)
  exact ⟨q,hq,(mul_comm _ _).trans_lt ((lt_div_iff₀ m.pos).mp h)⟩

theorem tangent_lower (pos : X →+ E) (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {M : ℝ} (hM : 0 ≤ M) (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (hd : Dense {q | m.LowBall (projectedPotential pos q)})
    {r : TailKind} {p : E} (ht : Tangent (m.level pos r) p)
    {a : ℝ} (ha : a < m.level pos r p) :
    ∀ᶠ z in (vanishing (atTop : Filter ℕ)).good μ, ∀ x, dist x 0 ≤ z.1 →
      a ≤ m.mean (projectedPotential pos p) z.1 x z.2 := by
  let ε := (m.level pos r p-a)/4
  have he : 0 < ε := by unfold ε; linarith only [ha]
  obtain ⟨q,hq,hclose⟩ := m.nearby _ p (hd p) he
  have hq' : m.LowBall (projectedPotential pos q) := hq
  have hh := hq' (a+ε) (a+2*ε) (by linarith only [he])
  have hk : a+3*ε < m.level pos r p := by unfold ε; linarith only [ha]
  have hlow := hh (by
    intro w hw hw'
    filter_upwards [m.tangent_hit pos hdist hM hpay ht hk w hw hw',
      rate_pos (vanishing (atTop : Filter ℕ)) μ] with z hz hn
    obtain ⟨x,hx,h⟩ := hz
    refine ⟨x,hx,?_⟩
    exact show a+2*ε ≤ _ by linarith only [mem_Ici.mp h,hclose,
      (abs_le.mp (m.mean_lip pos hdist p q hn x z.2)).2])
  filter_upwards [hlow,rate_pos (vanishing (atTop : Filter ℕ)) μ] with z hz hn
  intro x hx
  linarith only [hz x hx,hclose,(abs_le.mp (m.mean_lip pos hdist p q hn x z.2)).1]

theorem active_ball (pos : X →+ E) (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {M : ℝ} (hM : 0 ≤ M) (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (hd : Dense {q | m.LowBall (projectedPotential pos q)})
    {r : TailKind} {p : E} (hp : Active (m.level pos r) p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in (vanishing (atTop : Filter ℕ)).good μ, ∀ x, dist x 0 ≤ z.1 →
      |m.mean (projectedPotential pos p) z.1 x z.2 - m.level pos r p| < ε := by
  obtain ⟨q,hq,hclose⟩ := m.nearby _ p
    (active_mem_closure (m.level_continuous pos hdist hpay r) hp) (show 0 < ε/3 by positivity)
  have hl := m.level_lip pos hdist hpay r p q
  have hlo := m.tangent_lower pos hdist hM hpay hd (p := q) (r := r) hq
    (show m.level pos r p-2*ε/3 < _ by linarith only [hclose,he,hl])
  have hsub : (vanishing (atTop : Filter ℕ)).good μ ≤ r.horizons.good μ :=
    Rate.good_mono (fun _ h => fun _ hδ =>
      TailKind.small.vanish (r := r) h tendsto_natCast_atTop_atTop hδ)
  have hhi := (m.peak_tail (projectedPotential pos p) zero_le_one hpay r.horizons).upper_eventually
    (show m.level pos r p < m.level pos r p+ε/2 by linarith only [he])
  filter_upwards [hlo,hhi.filter_mono hsub,rate_pos (vanishing (atTop : Filter ℕ)) μ] with z hz hu hn
  intro x hx
  obtain ⟨_,_,_,hmax⟩ := m.peak_spec (projectedPotential pos p) zero_le_one z
  rw [abs_lt]
  constructor
  · linarith only [hz x hx,hclose,(abs_le.mp (m.mean_lip pos hdist p q hn x z.2)).1]
  · linarith only [he,(hmax x (by rwa [one_mul])).trans hu]

end
end FiniteRange.Games.TranslateModel
