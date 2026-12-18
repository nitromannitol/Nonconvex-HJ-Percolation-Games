import FiniteRange.Games.Assembly.TailEvent
import FiniteRange.Games.Assembly.LowSlopes

/-! H8 and H11. Uniform successful annuli at every center, using only
threshold equality at the preceding strong exponent when that exists. -/
open MeasureTheory Filter Set
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (pos : X →+ E)

def Prior (r : TailKind) : Prop :=
  ∀ i : ℕ, r = .strong (i+1) → ∀ p, m.level pos (.strong i) p = m.floorLevel pos (.strong i) p

theorem prior_of_low {r : TailKind} (hr : m.Prior pos r) {M : ℝ}
    (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    {p : E} {b : ℝ} (hp : m.Low pos b p) :
    m.PriorUpper r.priorPower b (projectedPotential pos p) := by
  intro A hA u hu
  rcases Nat.eq_zero_or_pos r.priorPower with he|he
  · rw [he]
    apply rapid_zero
    apply (vanishing atTop).mono _ (m.low_enlarge pos hp hA)
    exact Eventually.of_forall fun _ => measureReal_mono
      (fun _ ⟨x,hx,hv⟩ => ⟨x,hx,hu.trans hv⟩) (measure_ne_top μ _)
  have hh : ∃ i, r = .strong (i+1) := by
    cases r with
    | strong i => cases i with
      | zero => exact (Nat.lt_irrefl _ he).elim
      | succ i => exact ⟨i,rfl⟩
    | _ => exact (Nat.lt_irrefl _ he).elim
  obtain ⟨i,rfl⟩ := hh
  have hl := (hr i rfl p).le.trans (m.low_floor pos h hp (.strong i))
  exact (TailKind.strong_iff i).mp (m.above_level pos p h hA (hl.trans_lt hu))

open scoped Classical in
theorem low_rings (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {r : TailKind} (hr : m.Prior pos r) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M) {b j ν : ℝ}
    (hj : 2 ≤ j) (hν : 0 < ν) (hu : ν < 1)
    (P : Finset E) (hp : ∀ p ∈ P, m.Low pos b p) :
    ∀ᶠ z in r.horizons.good μ, m.Rings (P.image (projectedPotential pos))
      (b+1/j) j z.1 (r.length ν z.1) z.2 := by
  rw [r.horizons.eventually_pair μ]
  apply TailKind.amplified_small hν
  apply m.rapid_rings hj _ _ _ (r.length_le hu) (r.length_top hν)
  · intro q hq
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hq
    exact m.prior_of_low pos hr h (hp p hp')
  · intro q hq
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨M+m.D*‖p‖,add_nonneg hM (mul_nonneg m.pos.le (norm_nonneg _)),
      h.mono fun _ hω => m.projected_payoff pos hdist p hω⟩

end
end FiniteRange.Games.TranslateModel
