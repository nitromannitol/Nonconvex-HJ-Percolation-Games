import FiniteRange.Shared.Grid
import FiniteRange.Shared.Split
import FiniteRange.HJ.LocalContact
import FiniteRange.HJ.RandomField

/-! HJ G2. Fixed cover before testing the environment. The center events
use the closed doubled ball. -/
open MeasureTheory ProbabilityTheory Set Metric
namespace FiniteRange.HJ
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : ℕ} {R R' M P v v' c s ρ : ℝ} {q : Space d}
  {H : Ω → Hamiltonian d} {b : Ω → ℝ → Space d → Space d → ℝ}

def contactEvent (b : Ω → ℝ → Space d → Space d → ℝ) (M P R v c : ℝ)
    (q a : Space d) : Set Ω :=
  {ω | ∃ y, dist y a ≤ R ∧ ContactAt (b ω) M P R v c q y}

def slopeEvent (b : Ω → ℝ → Space d → Space d → ℝ) (R c s : ℝ)
    (q a : Space d) : Set Ω :=
  {ω | ∃ z, dist z a ≤ R ∧ c ≤ b ω s z q}

theorem contact_probability
    (hM : 0 < M) (hs : 0 < s) (hR : R = M*s) (hR' : 11*R ≤ R')
    (hv' : 0 ≤ v') (hv : v' ≤ v)
    (hgap : 10*v*R < (v-v')*(R'-R)) (hq : ‖q‖ ≤ P)
    (hr : ρ < R)
    (hdep : ∀ E F : Set (Space d), MeasurableSet E → MeasurableSet F →
      SeparatedBy ρ E F → Indep (restrictionSigma H E) (restrictionSigma H F) μ)
    (hlocal : ∀ a, MeasurableSet[restrictionSigma H (closedBall a (2*R))]
      (contactEvent b M P R v c q a))
    (hstat : ∀ a, μ.real (contactEvent b M P R v c q a) =
      μ.real (contactEvent b M P R v c q 0))
    (hw : ∀ a, μ.real (slopeEvent b R c s q a) = μ.real (slopeEvent b R c s q 0)) :
    μ.real (contactEvent b M P R' v' c q 0) ≤
      ((4 * R' * (d+1 : ℝ) / R + 1)^d)^2 *
      (μ.real (contactEvent b M P R v c q 0)^2 + μ.real (slopeEvent b R c s q 0)) := by
  have hR0 : 0 < R := hR.symm ▸ mul_pos hM hs
  have hR'0 : 0 < R' := by linarith
  have hd : 0 < (d+1 : ℝ) := by positivity
  obtain ⟨S,_,hcard,hcover⟩ := Shared.euclidean_grid (d := d)
    {x | ‖x‖ ≤ 2*R'} (R := 2*R') (by positivity) (div_pos hR0 hd) (fun _ hx => hx)
  rw [mul_div_cancel₀ R hd.ne'] at hcover
  rw [show 2*(2*R') / (R / (d+1 : ℝ)) = 4 * R' * (d+1 : ℝ) / R by
    rw [div_div_eq_mul_div]; ring] at hcard
  refine le_trans (Shared.split_probability (C := contactEvent b M P R v c q)
    (W := slopeEvent b R c s q) S (fun a a' => 7*R < dist a a')
    (fun a _ => (hstat a).le) (fun a _ => (hw a).le) ?_ ?_)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2)
      (add_nonneg (sq_nonneg _) measureReal_nonneg))
  · intro a _ a' _ hfar
    have hsep : SeparatedBy ρ (closedBall a (2*R)) (closedBall a' (2*R)) := by
      refine ⟨3*R,by linarith,?_⟩
      intro x hx y hy
      exact (Shared.separated_supports (mem_closedBall.mp hx) (mem_closedBall.mp hy) hfar).le
    exact (indep_iff_forall_indepSet μ).mp
      (hdep _ _ isClosed_closedBall.measurableSet isClosed_closedBall.measurableSet hsep)
      _ _ (hlocal a) (hlocal a')
  rintro ω ⟨y,hy,h⟩
  rw [dist_zero_right] at hy
  rcases contact_split hM hs hR hR' hv' hv hgap hq hy h with
    ⟨z,hz,hb⟩ | ⟨z,hz,hzy,hcy,hcz⟩
  · obtain ⟨a,ha,hza⟩ := hcover z hz
    exact Or.inl ⟨a,ha,z,hza,hb⟩
  obtain ⟨a,ha,hza⟩ := hcover z hz
  obtain ⟨a',ha',hya⟩ := hcover y (show ‖y‖ ≤ 2*R' by linarith)
  have hfar := Shared.separated_centers hza hya (by rwa [dist_eq_norm])
  exact Or.inr ⟨a,ha,a',ha',hfar,⟨z,hza,hcz⟩,⟨y,hya,hcy⟩⟩

end FiniteRange.HJ
