import FiniteRange.Shared.LogTail
import FiniteRange.Shared.Convergence
import FiniteRange.Shared.CompactTail

/-! HJ §2.1 and the strong classes in Games §3. The time variable may be real
or discrete via the clock T. The two observations can differ for ball tests. -/
open Filter MeasureTheory Real Topology
namespace FiniteRange.Shared
noncomputable section

variable {ι Ω : Type*} [MeasurableSpace Ω] {F : Filter ι} [F.NeBot] {T : ι → ℝ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {l : ℕ}

def strong (hT : Tendsto T F atTop) (hl : l ≠ 0) : Rate F :=
  rapidRate ((logPower_tendsto hl).comp hT)

variable (hT : Tendsto T F atTop) (hl : l ≠ 0)

theorem strong_upper (X : ι × Ω → ℝ) :
    upper ((strong hT hl).good μ) X =
      sInf {a | ∀ A : ℝ, 0 < A → ∀ᶠ t in F,
        μ.real {ω | a < X (t,ω)} ≤ exp (-A * log (T t) ^ l)} := by
  unfold upper
  apply congrArg sInf
  exact Set.ext fun _ => (strong hT hl).upper_iff μ

theorem strong_lower (X : ι × Ω → ℝ) :
    lower ((strong hT hl).good μ) X =
      sSup {a | ∀ A : ℝ, 0 < A → ∀ᶠ t in F,
        μ.real {ω | X (t,ω) < a} ≤ exp (-A * log (T t) ^ l)} := by
  unfold lower
  apply congrArg sSup
  exact Set.ext fun _ => (strong hT hl).lower_iff μ

theorem strong_range {X : ι × Ω → ℝ} {a b : ℝ}
    (h : ∀ᶠ t in F, ∀ ω, a ≤ X (t,ω) ∧ X (t,ω) ≤ b) :
    a ≤ lower ((strong hT hl).good μ) X ∧
    lower ((strong hT hl).good μ) X ≤ upper ((strong hT hl).good μ) X ∧
    upper ((strong hT hl).good μ) X ≤ b := by
  have hb : ∀ᶠ z in (strong hT hl).good μ, a ≤ X z ∧ X z ≤ b :=
    (strong hT hl).of_eventually μ (P := fun t ω => a ≤ X (t,ω) ∧ X (t,ω) ≤ b) h
  have hx : TailBound ((strong hT hl).good μ) X :=
    ⟨⟨a,hb.mono fun _ hi => hi.1⟩,⟨b,hb.mono fun _ hi => hi.2⟩⟩
  exact ⟨hx.le_lower (hb.mono fun _ hi => hi.1),
    lower_le_upper hx hx (Eventually.of_forall fun _ => le_rfl),
    hx.upper_le (hb.mono fun _ hi => hi.2)⟩

theorem strong_limit {X : ι × Ω → ℝ} (h : TailBound ((strong hT hl).good μ) X)
    (he : upper ((strong hT hl).good μ) X = lower ((strong hT hl).good μ) X) :
    Tendsto X ((vanishing F).good μ) (𝓝 (upper ((strong hT hl).good μ) X)) :=
  (tendsto_of_coincident h he).mono_left
    (vanishing_good_le_rapid ((logPower_tendsto hl).comp hT))

theorem strong_unique {k : ℕ} (hk : k ≠ 0) {X : ι × Ω → ℝ}
    (h : TailBound ((strong hT hl).good μ) X)
    (he : upper ((strong hT hl).good μ) X = lower ((strong hT hl).good μ) X)
    (h' : TailBound ((strong hT hk).good μ) X)
    (he' : upper ((strong hT hk).good μ) X = lower ((strong hT hk).good μ) X) :
    upper ((strong hT hl).good μ) X = upper ((strong hT hk).good μ) X :=
  tendsto_nhds_unique (strong_limit μ hT hl h he) (strong_limit μ hT hk h' he')

end
end FiniteRange.Shared
