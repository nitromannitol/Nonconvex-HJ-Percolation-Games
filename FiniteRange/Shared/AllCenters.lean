import FiniteRange.Shared.Annulus

/-! The simultaneous annulus estimate, HJ G4. -/
open Filter Set MeasureTheory ProbabilityTheory Real Metric
namespace FiniteRange.HJ
open FiniteRange.Shared

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d k : ℕ} {X : Observation d Ω} {H : Ω → Hamiltonian d} {J M P ρ a b : ℝ}

theorem all_centers (hM : 1 ≤ M) (hk : k ≠ 0) (E : ℝ → Space d → Set Ω)
    (h : ∀ A : ℝ, 0 < A → ∀ᶠ T : ℝ in atTop, ∀ y : Space d,
      μ.real (E T y) ≤ exp (-A * log T^k)) (F : ℝ → Set Ω)
    (hf : ∀ᶠ T : ℝ in atTop, ∀ ω ∈ F T, ∃ x : Space d, ‖x‖ ≤ M*T ∧
      ∀ y, dist x y ≤ 1 → ω ∈ E T y) :
    LogTail k (fun T => μ.real (F T)) := by
  let C := (2*M*(d+1 : ℝ)+1)^d
  let g := fun T => μ.real (F T)/(C*|T|^d)
  have hm := zero_lt_one.trans_le hM
  have hc : 0 < C := by unfold C; positivity
  have hg : LogTail k g := by
    intro A hA
    filter_upwards [h A hA,hf,eventually_ge_atTop 1] with T he hT ht
    have ht0 := zero_lt_one.trans_le ht
    have hd : 0 < (d+1 : ℝ) := by positivity
    obtain ⟨S,_,hcard,hcover⟩ := euclidean_grid (d := d)
      {x | ‖x‖ ≤ M*T} (R := M*T) (by positivity) (div_pos zero_lt_one hd) (fun _ hx => hx)
    rw [mul_div_cancel₀ _ hd.ne'] at hcover
    unfold g
    rw [abs_of_pos ht0,div_le_iff₀ (by positivity),mul_comm (exp _)]
    refine le_trans (cover_probability S ?_ (fun y _ => he y))
      (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    · intro ω hω
      obtain ⟨x,hx,hbad⟩ := hT ω hω
      obtain ⟨y,hy,hxy⟩ := hcover x hx
      exact ⟨y,hy,hbad y hxy⟩
    unfold C
    rw [← mul_pow]
    apply hcard.trans
    apply pow_le_pow_left₀ (by positivity)
    rw [div_div_eq_mul_div,div_one]
    linarith
  have hn (T : ℝ) : 0 ≤ g T := div_nonneg measureReal_nonneg (by positivity)
  refine (hg.polynomial hk hn hc (Nat.cast_nonneg (α := ℝ) d)).mono ?_
  filter_upwards [eventually_gt_atTop 0] with T ht
  unfold g
  rw [rpow_natCast, abs_of_pos ht, mul_div_cancel₀ _ (by positivity)]

def GoodAnnulus (X : Observation d Ω) (M J b : ℝ) (Q : Finset (Space d))
    (T : ℝ) (ω : Ω) :=
  ∀ x : Space d, ‖x‖ ≤ M*T → ∃ R ∈ Icc (T^((1:ℝ)/2)) (T^((3:ℝ)/4)),
    ∀ q ∈ Q, ∀ z : Space d, R/J ≤ ‖z‖ → ‖z‖ ≤ J*R →
      X q (1/(8*M)*‖z‖) (x+z) ω ≤ b

theorem good_annulus (h : AffineLaw μ X) (hM : 1 ≤ M) (hJ : 1 ≤ J) (hP : 1 ≤ P)
    (hab : a < b) (Q : Finset (Space d)) (hq : ∀ q ∈ Q, ‖q‖ ≤ P)
    (ht : ∀ q ∈ Q, LogTail k (fun t => μ.real {ω | a < X q t 0 ω}))
    (hdep : ∀ E F : Set (Space d), MeasurableSet E → MeasurableSet F →
      SeparatedBy ρ E F → Indep (restrictionSigma H E) (restrictionSigma H F) μ)
    (hloc : ∀ q ∈ Q, ∀ t > 0, ∀ x, MeasurableSet[restrictionSigma H (closedBall x (M*t))]
      {ω | a < X q t x ω}) :
    LogTail (k+1) (fun T => μ.real {ω | ¬ GoodAnnulus X M J b Q T ω}) := by
  have hm := zero_lt_one.trans_le hM
  obtain ⟨s,hs,⟨f,hf,hf'⟩,hcmp⟩ := test_mesh h (show 0 < 1/(8*M) by positivity)
    (zero_lt_one.trans_le hJ) hab hP Q hq ht
  have htr := center_trials hM hJ (s := s) (fun i hi => (hs i hi).2) hdep
    (fun i hi => hloc _ (hs i hi).1) hf hf'
  refine all_centers hM (Nat.succ_ne_zero _) _ htr _ ?_
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp hcmp
  filter_upwards [eventually_gt_atTop 0,(tendsto_rpow_atTop
    (show (0:ℝ) < 1/2 by norm_num)).eventually (eventually_ge_atTop R₀)] with T hT hR ω hω
  simp only [GoodAnnulus] at hω
  obtain ⟨x,hx⟩ := not_forall.mp hω
  obtain ⟨hx,hbad⟩ := Classical.not_imp.mp hx
  refine ⟨x,hx,?_⟩
  intro y hxy R hwin
  by_contra he
  exact hbad ⟨R,by rwa [← ringWindow_eq hT],hR₀ R (hR.trans hwin.1) x y hxy ω he⟩

end FiniteRange.HJ
