import FiniteRange.Games.Assembly.ProjectedMean
import FiniteRange.Shared.GameRate

/-! H2/H11. First use the intrinsic ball thresholds on a translate.
For classes with spatial comparison the singleton thresholds agree. -/
open Filter Set MeasureTheory
namespace FiniteRange.Games
open FiniteRange.Shared
noncomputable section

def TailKind.horizons (r : TailKind) : Rate (atTop : Filter ℕ) :=
  r.rate (tendsto_natCast_atTop_atTop (R := ℝ))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem rate_ae (r : Rate (atTop : Filter ℕ)) {P : Ω → Prop} (hp : ∀ᵐ ω ∂μ, P ω) :
    ∀ᶠ z in r.good μ, P z.2 := by
  rw [r.eventually_iff μ (P := fun _ ω => P ω)]
  have hz : μ {ω | ¬ P ω} = 0 := hp
  simpa [measureReal_def,hz] using r.zero

theorem rate_pos (r : Rate (atTop : Filter ℕ)) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∀ᶠ z in r.good μ, 0 < z.1 :=
  r.of_eventually μ (P := fun n _ => 0 < n) ((eventually_gt_atTop 0).mono fun _ hn _ => hn)

namespace TranslateModel
variable {X I J E : Type*} [AddCommGroup X] [MetricSpace X]
  {d : ℕ} (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def peak (p : X →+ ℝ) (A : ℝ) (z : ℕ × Ω) :=
  sSup {b | ∃ x, dist x 0 ≤ A*z.1 ∧ m.mean p z.1 x z.2 = b}

omit [IsProbabilityMeasure μ] in
theorem peak_spec (p : X →+ ℝ) {A : ℝ} (hA : 0 ≤ A) (z : ℕ × Ω) :
    ∃ x, dist x 0 ≤ A*z.1 ∧ m.peak p A z = m.mean p z.1 x z.2 ∧
      ∀ y, dist y 0 ≤ A*z.1 → m.mean p z.1 y z.2 ≤ m.peak p A z := by
  classical
  let F := (m.finite 0 (A*z.1)).toFinset
  have hf (x : X) : x ∈ F ↔ dist x 0 ≤ A*z.1 := (m.finite _ _).mem_toFinset
  obtain ⟨x,hx,hh⟩ := Finset.exists_max_image F (fun y => m.mean p z.1 y z.2)
    ⟨0,(hf 0).mpr (by rw [dist_self]; positivity)⟩
  have he : m.peak p A z = m.mean p z.1 x z.2 := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨x,(hf x).mp hx,rfl⟩,fun _ ⟨y,hy,he⟩ => he ▸ hh y ((hf y).mpr hy)⟩
  exact ⟨x,(hf x).mp hx,he,fun y hy => he.symm ▸ hh y ((hf y).mpr hy)⟩

theorem peak_symbol (p : X →+ ℝ) {A : ℝ} (hA : 0 ≤ A)
    {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (r : Rate (atTop : Filter ℕ)) :
    ∀ᶠ z in r.good μ, |m.peak p A z - m.pureSymbol p| ≤ M := by
  filter_upwards [rate_pos r μ,rate_ae r h] with z hz hω
  obtain ⟨x,_,he,_⟩ := m.peak_spec p hA z
  rw [he]
  exact m.symbol_bound p hω hz x

theorem peak_tail (p : X →+ ℝ) {A : ℝ} (hA : 0 ≤ A)
    {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (r : Rate (atTop : Filter ℕ)) : TailBound (r.good μ) (m.peak p A) := by
  have hb := m.peak_symbol p hA h r
  exact ⟨⟨m.pureSymbol p-M,hb.mono fun z hz => by linarith [(abs_le.mp hz).1]⟩,
    ⟨m.pureSymbol p+M,hb.mono fun z hz => by linarith [(abs_le.mp hz).2]⟩⟩

theorem peak_lip (pos : X →+ E) (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {A : ℝ} (hA : 0 ≤ A) (r : Rate (atTop : Filter ℕ)) :
    ∀ᶠ z in r.good μ, ∀ p q, m.peak (projectedPotential pos p) A z ≤
      m.peak (projectedPotential pos q) A z + m.D*dist p q := by
  filter_upwards [rate_pos r μ] with z hz
  intro p q
  obtain ⟨x,hx,he,_⟩ := m.peak_spec (projectedPotential pos p) hA z
  obtain ⟨_,_,_,hl⟩ := m.peak_spec (projectedPotential pos q) hA z
  rw [he]
  linarith [(abs_le.mp (m.mean_lip pos hdist p q hz x z.2)).2,hl x hx]

def level (pos : X →+ E) (r : TailKind) (p : E) :=
  upper (r.horizons.good μ) (m.peak (projectedPotential pos p) 1)

theorem level_lip (pos : X →+ E) (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (r : TailKind) (p q : E) : m.level pos r p ≤ m.level pos r q + m.D*dist p q :=
  upper_transfer (m.peak_tail _ zero_le_one h _) (m.peak_tail _ zero_le_one h _)
    ((m.peak_lip pos hdist zero_le_one r.horizons).mono fun _ hh => hh p q)

end TranslateModel
end
end FiniteRange.Games
