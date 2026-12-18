import FiniteRange.Games.Assembly.AgeMesh
import FiniteRange.Games.Assembly.RingTest

/-! H8 and H9. A fixed tilt tested at every horizon in a proportional
interval, with a spatial radius that may depend on the scale. -/
open MeasureTheory Filter Set
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def window (p : X →+ ℝ) (a A R L u : ℝ) (z : X) : Set Ω :=
  {ω | ∃ k : ℕ, a*R ≤ k ∧ (k:ℝ) ≤ A*R ∧ ω ∈ m.hit p k L (Ioi u) z}

omit [IsProbabilityMeasure μ] in
theorem window_subset (p : X →+ ℝ) {ω : Ω} {M a A R L u ε : ℝ}
    (hb : ∀ x i j, |((m.game ω).tilt p).reward x i j| ≤ M)
    (z : X) {F : Finset ℕ} (hf : ∀ n ∈ F, 0 < n ∧ a/2*R ≤ n ∧ (n:ℝ) ≤ A*R)
    (hc : ∀ k : ℕ, a*R ≤ k → (k:ℝ) ≤ A*R →
      ∃ n ∈ F, ∃ l : ℕ, k=n+l ∧ 2*M*l ≤ ε*(k:ℝ))
    (hw : ω ∈ m.window p a A R L (u+ε) z) :
    ∃ n ∈ F, ω ∈ m.hit p n L (Ioi u) z := by
  obtain ⟨k,hk,hk',x,hx,hh⟩ := hw
  obtain ⟨n,hn,l,rfl,hl⟩ := hc k hk hk'
  have hn' := (hf n hn).1
  have hage := (abs_le.mp (((m.game ω).tilt p).average_age_bound m.rule hb hn' l x)).2
  rw [Nat.cast_add] at hl
  have he := hage.trans ((div_le_iff₀ (by positivity)).mpr hl)
  refine ⟨n,hn,x,hx,?_⟩
  change u+ε < m.mean p (n+l) x ω at hh
  exact show u < m.mean p n x ω from by unfold mean at *; linarith only [he,hh]

theorem window_bound (p : X →+ ℝ) {M a A ε : ℝ}
    (hM : 0 ≤ M) (hb : ∀ᵐ ω ∂μ, ∀ x i j, |((m.game ω).tilt p).reward x i j| ≤ M)
    (ha : 0 < a) (hA : 0 < A) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ R : ℝ in atTop, ∀ (L u v : ℝ), 0 ≤ v →
      (∀ n : ℕ, a/2*R ≤ n → (n:ℝ) ≤ A*R → μ.real (m.hit p n L (Ioi u) 0) ≤ v) →
      ∀ z, μ.real (m.window p a A R L (u+ε) z) ≤ K*v := by
  obtain ⟨K,hK⟩ := age_mesh ha hA he hM
  refine ⟨K,?_⟩
  filter_upwards [hK] with R hR L u v hv h z
  obtain ⟨F,hF,hf,hc⟩ := hR
  let S : Set Ω := {ω | ∀ x i j, |((m.game ω).tilt p).reward x i j| ≤ M}
  have hfull : m.window p a A R L (u+ε) z =ᵐ[μ] (m.window p a A R L (u+ε) z ∩ S : Set Ω) := by
    filter_upwards [hb] with ω hω
    exact propext ⟨fun h => ⟨h,hω⟩,fun h => h.1⟩
  rw [measureReal_congr hfull]
  refine (cover_probability (E := fun n => m.hit p n L (Ioi u) z) F
    (fun ω hω => m.window_subset p hω.2 z hf hc hω.1) ?_).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hF) hv)
  intro n hn
  rw [m.hit_law p n L measurableSet_Ioi]
  exact h n (hf n hn).2.1 (hf n hn).2.2

omit [IsProbabilityMeasure μ] in
theorem ring_to_window (P : Finset (X →+ ℝ)) {j R u : ℝ} (a : X) {ω : Ω}
    (h : ω ∈ m.ringBad P u j R a) : ∃ p ∈ P, ω ∈ m.window p (1/j) 1 R (2*R) u a := by
  obtain ⟨p,hp,k,hk,x,_,hx,hD,hh⟩ := h
  refine ⟨p,hp,k,by rwa [one_div,inv_mul_eq_div],?_,x,hx,hh⟩
  have hl := mul_le_mul_of_nonneg_right m.one_le (Nat.cast_nonneg (α := ℝ) k)
  linarith only [hD,hx,hl,dist_nonneg (x:=x) (y:=a)]

end
end FiniteRange.Games.TranslateModel
