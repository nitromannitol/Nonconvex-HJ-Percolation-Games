import FiniteRange.Games.Assembly.TailEvent
import FiniteRange.Games.Assembly.LevelPair
import FiniteRange.Games.Assembly.BallTransfer
import FiniteRange.Games.Assembly.DiscountTest

/-! H10. Coincident ball levels give the common rate on each
proportional ball and compact slope set. The lower tail is exactly the
upper tail for the reflected game, with slope negated. -/
open Filter Set MeasureTheory Metric FiniteRange.Shared
namespace FiniteRange.Games.TranslateModel
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def tiltedGame (pos : X→+E) (ω : Ω) (p : E) :=
  (m.game ω).tilt (projectedPotential pos p)

theorem coincident_ball_good (pos : X→+E) {r : TailKind} {M : ℝ}
    (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j|≤M)
    (p : E) (heq : m.floorLevel pos r p=m.level pos r p)
    {A ε : ℝ} (_hA : 0≤A) (he : 0<ε) :
    ∀ᶠ z in r.horizons.good μ, ∀ x, dist x 0≤A*z.1 →
      |m.mean (projectedPotential pos p) z.1 x z.2-m.level pos r p|≤ε := by
  let a := m.level pos r p
  let B := max A 1
  have hB : 1≤B := le_max_right _ _
  have hupper := m.above_level pos p hpay (A:=B) (c:=a+ε) hB (by dsimp [a]; linarith only [he])
  have hlevel : m.reverse.level pos r (-p) = -a := by
    change -m.reverse.level pos r (-p)=a at heq
    linarith only [heq]
  have hlower := m.reverse.above_level pos (-p) (m.reverse_pay hpay)
    (A:=B) (c:=-a+ε) hB (by linarith only [hlevel,he])
  have hu : ∀ᶠ z in r.horizons.good μ,
      z.2∉m.hit (projectedPotential pos p) z.1 (B*z.1) (Ioi (a+ε)) 0 := by
    rw [r.horizons.eventually_pair μ]
    simp only [not_not]; exact hupper
  have hl : ∀ᶠ z in r.horizons.good μ,
      z.2∉m.reverse.hit (projectedPotential pos (-p)) z.1 (B*z.1) (Ioi (-a+ε)) 0 := by
    rw [r.horizons.eventually_pair μ]
    simp only [not_not]; exact hlower
  filter_upwards [hu,hl] with z hz hw x hx
  have hx' := hx.trans (mul_le_mul_of_nonneg_right (le_max_left A 1) (Nat.cast_nonneg _))
  apply abs_le.mpr
  constructor
  · by_contra! hn
    apply hw
    refine ⟨x,hx',?_⟩
    rw [m.reverse_mean pos (-p),neg_neg]
    exact show -a+ε < -m.mean (projectedPotential pos p) z.1 x z.2 by
      change m.mean _ _ _ _-a < -ε at hn
      linarith only [hn]
  · by_contra! hn
    exact hz ⟨x,hx',show a+ε<m.mean (projectedPotential pos p) z.1 x z.2 by
      change ε<m.mean _ _ _ _-a at hn
      linarith only [hn]⟩

theorem compact_good_of_points (pos : X→+E) (hdist : ∀ x y, dist x y=‖pos x-pos y‖)
    {r : TailKind} {M : ℝ} (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j|≤M)
    {Q : Set E} (hQ : IsCompact Q)
    {A ε : ℝ} (he : 0<ε) (S : Rate (atTop : Filter ℕ))
    (hs : ∀ p∈Q, ∀ᶠ z in S.good μ, ∀ x, dist x 0≤A*z.1 →
      |m.mean (projectedPotential pos p) z.1 x z.2-m.level pos r p|≤ε/2) :
    ∀ᶠ z in S.good μ, ∀ (p : Q) x, dist x 0≤A*z.1 →
      |m.mean (projectedPotential pos p.val) z.1 x z.2-m.level pos r p.val|≤ε := by
  letI := isCompact_iff_compactSpace.mp hQ
  have hD := m.pos
  let δ := ε/(4*m.D)
  have hδ : 0<δ := by dsimp [δ]; positivity
  let U := fun q : Q => ball q δ
  have ho : ∀ q : Q, IsOpen (U q) := fun _ => isOpen_ball
  have hc : univ⊆⋃ q : Q, U q := fun q _ => mem_iUnion.mpr ⟨q,mem_ball_self hδ⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U ho hc
  have hgood : ∀ᶠ z in S.good μ, ∀ q∈F, ∀ x,
      dist x 0≤A*z.1 → |m.mean (projectedPotential pos (q: E)) z.1 x z.2-
        m.level pos r (q:E)|≤ε/2 := by
    apply (eventually_all_finset F).mpr
    intro q _
    exact hs q q.property
  filter_upwards [hgood,rate_pos S μ] with z hz hn p x hx
  obtain ⟨q,hq,hpq⟩ := mem_iUnion₂.mp (hF (mem_univ p))
  have hpq' : dist (p:E) (q:E)<δ := hpq
  have hcost : m.D*dist (p:E) (q:E)≤ε/4 := by
    have hh := mul_le_mul_of_nonneg_left hpq'.le m.pos.le
    have heq' : m.D*δ=ε/4 := by dsimp [δ]; field_simp
    exact hh.trans_eq heq'
  have hupper := m.level_lip pos hdist hpay r (p:E) (q:E)
  have hlower := m.level_lip pos hdist hpay r (q:E) (p:E)
  rw [dist_comm (q:E) (p:E)] at hlower
  have hlev : |m.level pos r (q:E)-m.level pos r (p:E)|≤ε/4 :=
    abs_le.mpr ⟨by linarith only [hupper,hcost],by linarith only [hlower,hcost]⟩
  have hmean := (m.mean_lip pos hdist (p:E) (q:E) hn x z.2).trans hcost
  have hnear := hz q hq x hx
  calc
    _ = |(m.mean (projectedPotential pos (p:E)) z.1 x z.2-
          m.mean (projectedPotential pos (q:E)) z.1 x z.2)+
        (m.mean (projectedPotential pos (q:E)) z.1 x z.2-m.level pos r (q:E))+
        (m.level pos r (q:E)-m.level pos r (p:E))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add hmean hnear)) hlev).trans
        (by linarith only))

theorem coincident_compact_good (pos : X→+E) (hdist : ∀ x y, dist x y=‖pos x-pos y‖)
    {r : TailKind} {M : ℝ} (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j|≤M)
    {Q : Set E} (hQ : IsCompact Q) (heq : ∀ p∈Q, m.floorLevel pos r p=m.level pos r p)
    {A ε : ℝ} (hA : 0≤A) (he : 0<ε) :
    ∀ᶠ z in r.horizons.good μ, ∀ (p : Q) x, dist x 0≤A*z.1 →
      |m.mean (projectedPotential pos p.val) z.1 x z.2-m.level pos r p.val|≤ε := by
  exact m.compact_good_of_points pos hdist hpay hQ he r.horizons
    (fun p hp => m.coincident_ball_good pos hpay p (heq p hp) hA (half_pos he))

theorem coincident_compact_tail (pos : X→+E) (hdist : ∀ x y, dist x y=‖pos x-pos y‖)
    {r : TailKind} {M : ℝ} (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j|≤M)
    {Q : Set E} (hQ : IsCompact Q) (heq : ∀ p∈Q, m.floorLevel pos r p=m.level pos r p)
    {A ε : ℝ} (hA : 0≤A) (he : 0<ε) :
    r.small atTop Nat.cast (fun n : ℕ => μ.real
      (horizonBad (fun ω (p : Q) => m.tiltedGame pos ω p.val) m.rule 0
        (fun p : Q => m.level pos r p.val) A ε n)) := by
  have hh := (r.horizons.eventually_pair μ).mp
    (m.coincident_compact_good pos hdist hpay hQ heq hA he)
  apply r.horizons.mono _ hh
  exact Eventually.of_forall fun n => measureReal_mono
    (fun ω ⟨p,x,hx,hbad⟩ hgood => (not_le.mpr hbad) (hgood p x hx))
    (measure_ne_top μ _)

end
end FiniteRange.Games.TranslateModel
