import FiniteRange.Games.Assembly.LineIndependent
import FiniteRange.Games.Assembly.LineExteriorCommon
import FiniteRange.Games.Assembly.LineDecay

/-! L8–L9. The correction can use the whole environment. Only the
exterior error is multiplied by the probability at the smaller radius. -/
open Set MeasureTheory ProbabilityTheory Filter FiniteRange.Shared
namespace FiniteRange.Games
noncomputable section
variable {I J Ω : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def LineCorrectionTail (μ : Measure Ω) (q : I→J→ℤ) (g : Ω → PayoffField ℤ I J)
    (D : ℕ) (k : ℤ) (C c b : ℝ) (i : ℕ) : Prop :=
  ∃ C' : ℝ, 0≤C' ∧ ∀ w : ℝ, 0<w → LogTail i (fun R =>
    μ.real {ω | ¬LineTieCorrection q (g ω) D k C C' (w*R) (max 1 (Real.sqrt R)) c b})

theorem line_contact_decay (q : I→J→ℤ) (g : Ω → PayoffField ℤ I J)
    (hdep : FiniteRangeDependence dist μ g) (rule : Rule) (h : ℝ→ℝ)
    {D : ℕ} (hD : 1≤D) (hmove : ∀ i j, |q i j|≤(D:ℤ)) {k : ℤ} (hk : 1≤k)
    (both : Prop) {C M u b c : ℝ} (hC : 0≤C) (hM : 0≤M)
    (h₀ : h 0<u) (hu : u<b) (hc : b<c)
    (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    (hlo : ∀ᵐ ω ∂μ, ∃ᶠ t : ℕ in atTop, (latticeGame q (g ω)).average rule t k<u)
    (i : ℕ) (hQ : ∀ A ξ γ τ : ℝ, 0<A → 0<ξ → 0<γ → 0<τ →
      LogTail i (fun R => μ.real (lineExteriorBad q g rule h D A ξ γ τ R)))
    (hcorr : NeedsLineCorrection rule q k both → LineCorrectionTail μ q g D k C c b (i+1)) :
    LogTail (i+1) (fun R => μ.real (lineContact q g rule D c C k both R 0)) := by
  classical
  obtain ⟨C',hC',herr⟩ : ∃ C' : ℝ, 0≤C' ∧ ∀ w : ℝ, 0<w → LogTail (i+1) (fun R =>
      μ.real {ω | ¬(NeedsLineCorrection rule q k both →
        LineTieCorrection q (g ω) D k C C' (w*R) (max 1 (Real.sqrt R)) c b)}) := by
    by_cases hn : NeedsLineCorrection rule q k both
    · simpa only [hn,true_implies,LineCorrectionTail] using hcorr hn
    refine ⟨0,le_rfl,fun w _ a _ => Eventually.of_forall fun R => ?_⟩
    simp [hn,(Real.exp_pos _).le]
  obtain ⟨w,A,ξ,γ,τ,hw,hA,hξ,hγ,hτ,hex⟩ :=
    line_exterior_common rule q h both hD hmove hk hC hC' hM h₀ hu hc line_distance
  have hmov : ∀ i j, |(q i j:ℝ)|≤D := fun i j => by exact_mod_cast hmove i j
  obtain ⟨L,hL,hi⟩ := line_independent q g hdep rule h (Nat.cast_nonneg D) hmov
    c hC k both A ξ hγ τ
  refine line_decay hL i (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
    (hQ A ξ γ τ hA hξ hγ hτ) (herr w hw) ?_
  filter_upwards [hi,hex,eventually_ge_atTop 0] with R hind hcontra hR
  let E := lineExteriorBad q g rule h D A ξ γ τ R
  let F := lineContact q g rule D c C k both (R/L) 0
  let G := {ω | ¬(NeedsLineCorrection rule q k both →
    LineTieCorrection q (g ω) D k C C' (w*R) (max 1 (Real.sqrt R)) c b)}
  have hs : lineContact q g rule D c C k both R 0 ≤ᵐ[μ] ((E∩F)∪G : Set Ω) := by
    filter_upwards [hpay,hlo] with ω hp hl
    rintro ⟨W,hW⟩
    by_cases hx : ω∈G
    · exact Or.inr hx
    refine Or.inl ⟨fun he => hcontra (g ω) hp W hW (not_not.mp hx) he hl,W,?_⟩
    exact Game.lineContact_restrict _ _ _ _ (div_le_self hR hL.le) _ _ _ W hW
  have hp : μ.real (E∩F) = μ.real E * μ.real F := by
    unfold Measure.real
    rw [show μ (E∩F) = μ E * μ F from hind.measure_inter_eq_mul,ENNReal.toReal_mul]
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)).trans
    ((measureReal_union_le _ _).trans (le_of_eq (congrArg (· + μ.real G) hp)))

end
end FiniteRange.Games
