import FiniteRange.Games.Assembly.GapTransfer
import FiniteRange.Games.Assembly.SaddleTail
import FiniteRange.Games.GeneralEscape

/-! S5. The strict saddle and mixed generating tests each suffice
for the boundedness alternative in all three families of thresholds. -/
open MeasureTheory
namespace FiniteRange.Games
open scoped LatticeDistance
noncomputable section
variable {Ω I J K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}
  (q : I → J → Site d) {g : Ω → PayoffField (Site d) I J} {M D : ℝ}
  (hg : StandingHypotheses μ g M) (hD : 1≤D) (hb : ∀ i j, ‖embed (q i j)‖ ≤ D)
  (rule : Rule) (origin : Site d) (r : TailKind)

theorem gap_of_escape_tail (htail : ∀ A : ℝ, ∀ ε>0,
    ∃ R C c : ℝ, 0<R ∧ 0<C ∧ 0<c ∧ ∀ p ∈ moveSpan q, R≤‖p‖ → |symbol q rule p|≤A →
      ∃ h : ℝ, ∀ n : ℕ, 0<n → ∀ x : Site d,
      μ.real {ω | ε < |(sampleGame q g ω p).average rule n x-h|}≤C*Real.exp (-c*n)) :
    (onTranslate q hg hD hb rule origin).GapBound (moveGroupPosition q) r := by
  intro A ε he
  obtain ⟨R,C,c,_,hC,hc,ht⟩ := htail A (ε/3) (by positivity)
  refine ⟨R,?_⟩
  intro p hp hgap
  by_contra! hR
  obtain ⟨a,ha⟩ := ht p.val p.property hR.le hp
  let m := onTranslate q hg hD hb rule origin
  have hpay := onTranslate_pay q hg hD hb rule origin
  have hs := m.strong_site_gap (moveGroupPosition q) (moveGroup_separated q) hpay
    r.index p (ε:=ε/3) (a:=a) hC hc (by
      intro n hn
      simp only [m,onTranslate_mean,AddSubgroup.coe_zero,add_zero]
      exact ha n hn origin)
  have hh := hgap.trans ((m.gap_le_strong (moveGroupPosition q) hpay r p).trans hs)
  linarith only [he,hh]

theorem strict_saddle_gap (hz : StrictSaddles q rule) :
    (onTranslate q hg hD hb rule origin).GapBound (moveGroupPosition q) r :=
  gap_of_escape_tail q hg hD hb rule origin r
    (fun A _ hε => strict_saddle_tail q g hg rule hz A hε)

theorem generating_direction_gap [Fintype K] [Nonempty K]
    (e v : K → Site d) (f : K → SiteVector I J → ℝ) (hf : ∀ k, Measurable (f k))
    (hA : ∀ k, ∀ᵐ ω ∂μ, ∀ x, |f k (g ω x)|≤M)
    (hgen : ∀ z∈moveGroup q, ∃ n : K→ℕ, z=∑ k, n k • e k)
    (hdir : ∀ k, (∃ C, (latticeGame q (fun _ _ _ => 0)).ForcesMinVisit rule 0 (e k) C) ∨
      (∃ C, (latticeGame q (fun _ _ _ => 0)).ForcesMaxVisit rule 0 (-e k) C) ∨
      AvailablePair q g rule (e k) (v k) (f k) M μ) :
    (onTranslate q hg hD hb rule origin).GapBound (moveGroupPosition q) r :=
  gap_of_escape_tail q hg hD hb rule origin r (fun A _ hε =>
    general_direction_escape_tail q g hg rule e v f hf hA hgen hdir A hε)

end
end FiniteRange.Games
