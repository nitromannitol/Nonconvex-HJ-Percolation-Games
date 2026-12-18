import FiniteRange.Games.Assembly.HighRankCases

/-! H1, H10 and H11. Common compact convergence from the higher-rank criteria. -/
open Filter MeasureTheory Set
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E ι : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] (pos : X →+ E) (b : Module.Basis ι ℝ E)

def CompactLimits (r : TailKind) (v : E → ℝ) : Prop :=
  (∀ p q, v p ≤ v q + m.D*dist p q) ∧
  (∀ Q : Set E, IsCompact Q →
    let G := fun ω (p : Q) => m.tiltedGame pos ω p.val
    let h := fun p : Q => v p.val
    (∀ A≥0, ∀ ε>0, r.small atTop Nat.cast
      (fun n : ℕ => μ.real (horizonBad G m.rule 0 h A ε n))) ∧
    (∀ A≥0, ∀ ε>0, r.small atTop id
      (fun t : ℝ => μ.real (discountBad G m.rule 0 h A ε t)))) ∧
  ∀ᵐ ω ∂μ, ∀ Q : Set E, IsCompact Q →
    HorizonConverges (fun p : Q => m.tiltedGame pos ω p.val) m.rule 0
      (fun p : Q => v p.val) ∧
    DiscountConverges (fun p : Q => m.tiltedGame pos ω p.val) m.rule 0
      (fun p : Q => v p.val)

theorem limits_of_equal (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    {r : TailKind} (he : m.level pos r = m.floorLevel pos r) :
    m.CompactLimits pos r (m.level pos r) := by
  have hh := congrFun he.symm
  refine ⟨m.level_lip pos hdist h r, ?_, m.coincident_common_event pos hdist hM h hh⟩
  intro Q hQ
  obtain ⟨h₁,h₂,_⟩ := m.coincident_compact_limits pos hdist hM h hQ (r:=r)
    (fun p _ => hh p)
  exact ⟨h₁,h₂⟩

theorem high_rank_convergence [Nontrivial E] (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    (hcover : CoversSpace pos) (hsep : ∀ x y : X, dist x y < 1 → x = y)
    (hrank : 1 < Module.rank ℝ E)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    {r : TailKind} (hc : r.through (m.HighRankCase pos b)) :
    m.level pos r = m.floorLevel pos r ∧ m.CompactLimits pos r (m.level pos r) := by
  have step := fun {s} => m.criterion_of_case pos b hdist hcover hsep h (r:=s)
  have he := m.levels_equal pos b hdist hcover hrank hM h (r:=r)
    ⟨step hc.1, fun i j hi hj => step (hc.2 i j hi hj)⟩
  exact ⟨he,m.limits_of_equal pos hdist hM h he⟩

end
end FiniteRange.Games.TranslateModel
