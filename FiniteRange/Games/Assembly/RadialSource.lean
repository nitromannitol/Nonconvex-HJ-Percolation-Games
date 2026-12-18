import FiniteRange.Games.Assembly.BoundaryTrial
import FiniteRange.Games.Assembly.RadialContact

/-! H1(ii) and H11. The trigger can be a high at the origin or
anywhere in the unit ball. In the first case the application needs
equality of the site and ball upper thresholds. -/
open Filter MeasureTheory Set Topology Real
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (pos : X →+ E)

def trigger (ball : Bool) (p : X →+ ℝ) : ℕ × Ω → ℝ :=
  if ball then m.peak p 1 else m.point p

def Radial (r : TailKind) (ball : Bool) : Prop :=
  ∀ p : E, ∀ c e : ℝ, c < e → ∃ B α : ℝ, 0 < B ∧ 0 < α ∧
    ∀ᶠ ν : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ z in r.horizons.good μ,
      e < m.trigger ball (projectedPotential pos p) z →
      ∃ y W, dist y 0 ≤ (if ball then 2 else 1)*(z.1*exp (r.length ν z.1/2)) ∧
        RadialContact (m.game z.2) m.rule (projectedPotential pos p) W y c
          (α*z.1) B (r.start ν z.1)

private theorem radial_scale (r : TailKind) {B α j ν : ℝ}
    (_hB : 0 < B) (hα : 0 < α) (hj : 0 < j) (hν : 0 < ν) :
    ∀ᶠ N : ℕ in atTop, ∀ R ∈ Icc (N*exp (-r.length ν N)) (N*exp (-r.length ν N/2)),
      R ≤ α*N ∧ B*r.start ν N ≤ R/j := by
  have ht := r.length_top hν
  filter_upwards [ht.eventually (eventually_ge_atTop (-2*log α)),
    (tendsto_exp_atTop.comp ht).eventually (eventually_ge_atTop (B*j))] with N hn hh R hR
  constructor
  · have he := exp_le_exp.mpr (show -r.length ν N/2 ≤ log α by linarith only [hn])
    rw [exp_log hα] at he
    exact hR.2.trans ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq (mul_comm _ _))
  rw [le_div_iff₀ hj]
  apply le_trans _ hR.1
  calc
    _ = B*j*r.start ν N := by ring
    _ ≤ exp (r.length ν N)*r.start ν N :=
      mul_le_mul_of_nonneg_right hh (by unfold TailKind.start; positivity)
    _ = _ := by
      rw [TailKind.start,mul_left_comm,← exp_add]
      ring_nf

theorem radial_supply {r : TailKind} {ball : Bool} (hr : m.Radial pos r ball)
    {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (p : E) (hs : ball = false → m.siteUpper pos r p = m.level pos r p)
    {b c e : ℝ} (hce : c < e) (he : e < m.level pos r p) :
    ∃ A : ℝ, 1 ≤ A ∧ m.Supply pos p r b c A univ True := by
  obtain ⟨B,α,hB,hα,hh⟩ := hr p c e hce
  let C := max B 1
  have hc : 1 ≤ C := le_max_right _ _
  have hc' : 0 ≤ C := zero_le_one.trans hc
  have hD := m.pos
  let P := projectedPotential pos p
  have ht : TailBound (r.horizons.good μ) (m.trigger ball P) := by
    cases ball
    · exact m.point_tail P h r.horizons
    · exact m.peak_tail P zero_le_one h r.horizons
  have hu : e < upper (r.horizons.good μ) (m.trigger ball P) := by
    cases ball
    · exact he.trans_eq (hs rfl).symm
    · exact he
  refine ⟨C+1,by linarith only [hc],1/(1+m.D),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with j hj F _
  refine ⟨C,hc',fun _ => ⟨hc,le_rfl⟩,?_⟩
  filter_upwards [hh,self_mem_nhdsWithin] with ν hv hν Q hQ
  have hs := high_environment ht hu (P:=fun N ω => Q N ω ∧
    (e < m.trigger ball P (N,ω) → ∃ y W,
      dist y 0 ≤ (if ball then 2 else 1)*(N*exp (r.length ν N/2)) ∧
      RadialContact (m.game ω) m.rule P W y c (α*N) B (r.start ν N))) (hQ.and hv)
  apply (hs.and_eventually ((radial_scale r hB hα hj hν).and (eventually_gt_atTop 0))).mono
  rintro N ⟨⟨ω,hhigh,hq,himp⟩,hscale,hN⟩
  refine ⟨ω,hq,?_⟩
  intro hrings
  obtain ⟨y,W,hy,hw⟩ := himp hhigh
  have hy' := hy.trans (mul_le_mul_of_nonneg_right
    (show (if ball then 2 else 1 : ℝ) ≤ 2 by split <;> norm_num) (by positivity))
  obtain ⟨R,hR,hgood⟩ := hrings y hy'
  obtain ⟨hsize,hcost⟩ := hscale R hR
  have hpos := (show 0 < (N:ℝ)*exp (-r.length ν N) by positivity).trans_le hR.1
  refine ⟨⟨y,y,R,W,hy',hR,hgood,by rw [dist_self]; positivity,?_,?_⟩⟩
  · apply RadialContact.to_boundary hw hD.le _ m.jump
    rw [← mul_assoc,mul_one_div_cancel (by positivity),one_mul]
    exact hsize
  · intro x hx _
    have hh' := mul_le_mul_of_nonneg_right (show B ≤ C from le_max_left _ _) (dist_nonneg (x:=x) (y:=y))
    linarith only [hw.height x (hx.trans hsize),hh',hcost]

end
end FiniteRange.Games.TranslateModel
