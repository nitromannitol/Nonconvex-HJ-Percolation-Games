import FiniteRange.Games.Assembly.WitnessSelection
import FiniteRange.Games.Assembly.WitnessFrontier
import FiniteRange.Games.Assembly.RadialSource
import FiniteRange.Games.Assembly.EscapeSource

/-! H9. The actual boundary proposition for either high-contact
hypothesis and for escape. Low slopes are tested on the unit ball. -/
open Filter Set MeasureTheory
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E ι : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
  (pos : X →+ E) (basis : Module.Basis ι ℝ E)

def ContactCase (r : TailKind) :=
  (∃ ball, m.Radial pos r ball ∧
    (ball = false → ∀ p, m.siteUpper pos r p = m.level pos r p)) ∨
  (m.GapBound pos r ∧ ∀ p, m.Spatial (projectedPotential pos p) (positiveSteps pos basis) r.horizons)

omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem supply_cases (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    {r : TailKind} (hs : m.ContactCase pos basis r)
    (p : E) {b c' c e : ℝ} (hbc : b < c') (hcc : c' < c) (hce : c < e)
    (he : e < m.level pos r p) :
    ∃ (C : ℝ) (radial : Prop), 1 ≤ C ∧
      m.Supply pos p r b c C (stepsFor pos basis radial) radial ∧
      (¬radial → ∀ q, m.Low pos b q → c' ≤ m.level pos r q → ‖q-p‖ ≤ C) := by
  rcases hs with ⟨ball,hr,ht⟩|⟨hg,hsp⟩
  · obtain ⟨C,hC,hc⟩ := m.radial_supply pos hr h p (fun hb => ht hb p) (b:=b) hce he
    have hK : stepsFor pos basis True = univ := by ext; simp [stepsFor]
    exact ⟨C,True,hC,by rwa [hK],fun hn => (hn trivial).elim⟩
  obtain ⟨C,hC,hc⟩ := m.escape_cap pos hg h p hbc
  have hK : stepsFor pos basis False = positiveSteps pos basis := by
    ext; simp [stepsFor,positiveSteps]
  refine ⟨C,False,hC,?_,fun _ => hc⟩
  rw [hK]
  exact m.escape_supply pos hdist hM h (hsp p) (hbc.trans hcc) hce he C

private theorem hull_parameters {D C b c c' : ℝ} (hD : 0 < D) (_hC : 1 ≤ C)
    (hbc : b < c) (hcc : c' < c) :
    ∃ δ H : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧ 4*δ ≤ (c-b)/(128*D) ∧ 2 ≤ H ∧ D ≤ H ∧
      c' < c-2*(C+1)/H := by
  let δ := min (1/8) ((c-b)/(128*D)/4)
  let H := max 2 (max D (2*(C+1)/(c-c')+1))
  have hH : 2 ≤ H := le_max_left _ _
  have hd : D ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hgap : 2*(C+1)/(c-c') < H := (lt_add_one _).trans_le
    ((le_max_right _ _).trans (le_max_right _ _))
  have hp := sub_pos.mpr hbc
  refine ⟨δ,H,by unfold δ; positivity,min_le_left _ _,?_,hH,hd,?_⟩
  · linarith only [show δ ≤ (c-b)/(128*D)/4 from min_le_right _ _]
  · have hh : 2*(C+1)/H < c-c' := by
      rw [div_lt_iff₀ (hD.trans_le hd)]
      linarith only [(div_lt_iff₀ (sub_pos.mpr hcc)).mp hgap]
    linarith only [hh]

theorem convex_boundary (hdist : ∀ x y, dist x y = ‖pos x-pos y‖) (hcover : CoversSpace pos)
    (hrank : 1 < Module.rank ℝ E)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    {r : TailKind} (hr : m.Prior pos r)
    (hd : Dense {q | m.reverse.LowBall (projectedPotential pos q)})
    (hs : m.ContactCase pos basis r) :
    ∀ p a b, a < b → ¬ Plateau (m.floorLevel pos r) a →
      m.floorLevel pos r p = a → b < m.level pos r p →
      ConvexGapBody (m.floorLevel pos r) (m.level pos r) p a b := by
  intro p a b hab hnp hp hu
  obtain ⟨e,hbe,he⟩ := exists_between hu
  obtain ⟨c,hbc,hce⟩ := exists_between hbe
  obtain ⟨c',hbc',hcc⟩ := exists_between hbc
  obtain ⟨C,radial,hC,hsupply,hcap⟩ := m.supply_cases pos basis hdist hM h hs p hbc' hcc hce he
  obtain ⟨δ,H,hδ,hδ',hgap,hH,hD,hgap'⟩ := hull_parameters m.pos hC hbc hcc
  have hact (x : E) (hx : m.floorLevel pos r x = a) : Active (m.floorLevel pos r) x := by
    intro hn
    exact hnp ⟨x,hn.mono fun _ h' => h'.trans hx⟩
  let L := {x | m.Low pos b x}
  have hl (x : E) (hx : m.floorLevel pos r x = a ∨ m.level pos r x < b) : x ∈ L := by
    rcases hx with h₁|h₂
    · exact m.low_of_active pos hdist hM h hd (hact x h₁) (h₁.trans_lt hab)
    exact m.low_of_upper pos h h₂
  obtain ⟨n,q,hlist,hq,hterm,hK,hstrict,hbody,hi,hb⟩ :=
    boundary_terminal_body L p C δ hC hδ hδ' (hl p (Or.inl hp))
  apply m.witness_frontier pos hdist hrank hab hbc hC hM hδ hH hD hgap'
    (m.floor_continuous pos hdist h r) L hl hcap hterm hK hstrict hbody hi hb
  intro u hu ξ hξ τ hτ
  exact m.choose_witness pos basis hdist hcover hr hM h hd (hact p hp) hsupply hC hbc
    hδ hδ' hgap hH hlist hq hb (hp.trans_lt hu) hξ hτ

theorem boundary (hdist : ∀ x y, dist x y = ‖pos x-pos y‖) (hcover : CoversSpace pos)
    (hrank : 1 < Module.rank ℝ E)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    {r : TailKind} (hr : m.Prior pos r)
    (hd : Dense {q | m.reverse.LowBall (projectedPotential pos q)})
    (hs : m.ContactCase pos basis r) :
    Boundary (m.floorLevel pos r) (m.level pos r) := by
  intro p a b hab hnp hp hu
  exact (m.convex_boundary pos basis hdist hcover hrank hM h hr hd hs p a b hab hnp hp hu).gap

end
end FiniteRange.Games.TranslateModel
