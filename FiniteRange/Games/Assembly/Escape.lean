import FiniteRange.Games.Assembly.LevelPair

/-! H10. The region with separated thresholds cannot extend forever
along a suitable ray. The symbol may vanish on the entire space. -/
open Filter MeasureTheory
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (pos : X →+ E)

def GapBound (r : TailKind) : Prop :=
  ∀ A ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ p, |m.symbolAt pos p| ≤ A →
    ε ≤ m.level pos r p-m.floorLevel pos r p → ‖p‖ ≤ R

omit [IsProbabilityMeasure μ] in
theorem symbol_scale (p : E) {t : ℝ} (ht : 0 ≤ t) :
    m.symbolAt pos (t • p) = t*m.symbolAt pos p := by
  simpa only [symbolAt,pureSymbol,projectedPotential_smul,mul_neg,add_zero] using
    matrixValue_affine m.rule t 0 ht (fun i j => -projectedPotential pos p (m.moves i j))

omit [IsProbabilityMeasure μ] in
theorem symbol_lip (hdist : ∀ x y, dist x y = ‖pos x-pos y‖) (p q : E) :
    |m.symbolAt pos p-m.symbolAt pos q| ≤ m.D*dist p q := by
  apply matrixValue_abs_sub_le
  intro i j
  rw [neg_sub_neg,abs_sub_comm]
  exact m.slope_increment pos hdist p q i j

omit [IsProbabilityMeasure μ] in
theorem symbol_ray (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    (p : E) {e : E} (he : m.symbolAt pos e ≠ 0) :
    Tendsto (fun t : ℝ => |m.symbolAt pos (p+t • e)|) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop 0,
    eventually_ge_atTop ((b+m.D*‖p‖)/|m.symbolAt pos e|)] with t ht hb
  have h := (abs_sub_abs_le_abs_sub (m.symbolAt pos (t • e))
    (m.symbolAt pos (p+t • e))).trans (m.symbol_lip pos hdist _ _)
  rw [m.symbol_scale pos e ht,abs_mul,abs_of_nonneg ht,dist_comm,dist_eq_norm,
    add_sub_cancel_right] at h
  linarith only [h,(div_le_iff₀ (abs_pos.mpr he)).mp hb]

theorem gap_ray [Nontrivial E] (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    {r : TailKind} (hg : (∃ e, m.symbolAt pos e ≠ 0) ∨ m.GapBound pos r)
    (p : E) (a b : ℝ) (hab : a < b) :
    ∃ γ : ℝ → E, Continuous γ ∧ γ 0 = p ∧ Escapes γ ∧ ∀ᶠ t in atTop,
      ¬ (m.floorLevel pos r (γ t) ≤ a ∧ b ≤ m.level pos r (γ t)) := by
  let A := max (a+M) (M-b)
  have bound (q : E) (hq : m.floorLevel pos r q ≤ a ∧ b ≤ m.level pos r q) :
      |m.symbolAt pos q| ≤ A := by
    obtain ⟨h₁,_,_,_,h₂⟩ := m.order pos r q h
    rw [abs_le]
    exact ⟨by linarith only [h₂,hq.2,show M-b ≤ A from le_max_right _ _],
      by linarith only [h₁,hq.1,show a+M ≤ A from le_max_left _ _]⟩
  rcases hg with ⟨e,he⟩ | hb
  · have he0 : e ≠ 0 := by
      rintro rfl
      have h₀ := m.symbol_scale pos (0:E) (le_refl (0:ℝ))
      exact he (by simpa only [zero_smul,zero_mul] using h₀)
    have ht : Tendsto (fun t : ℝ => ‖p+t • e‖) atTop atTop := by
      apply tendsto_atTop.mpr
      intro c
      filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop ((c+‖p‖)/‖e‖)] with t ht hh
      have hle := norm_sub_le (p+t • e) p
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht] at hle
      linarith only [hle,(div_le_iff₀ (norm_pos_iff.mpr he0)).mp hh]
    refine ⟨fun t => p+t • e,continuous_const.add (continuous_id.smul continuous_const),
      by simp,escapes_of_norm ht,?_⟩
    filter_upwards [(m.symbol_ray pos hdist p he).eventually (eventually_gt_atTop A)] with t hA
    exact fun hh => hA.not_ge (bound _ hh)
  · obtain ⟨R,hR⟩ := hb A (b-a) (sub_pos.mpr hab)
    obtain ⟨e,he⟩ := exists_norm_eq E zero_le_one
    have ht := ray_norm p e he
    refine ⟨fun t => p+t • e,continuous_const.add (continuous_id.smul continuous_const),
      by simp,escapes_of_norm ht,?_⟩
    filter_upwards [ht.eventually (eventually_gt_atTop R)] with t hR' hh
    exact hR'.not_ge (hR _ (bound _ hh) (sub_le_sub hh.2 hh.1))

theorem levels_equal_of_boundary [Nontrivial E] [FiniteDimensional ℝ E]
    (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    {r : TailKind} (hg : (∃ e, m.symbolAt pos e ≠ 0) ∨ m.GapBound pos r)
    (hd : Dense {q | m.LowBall (projectedPotential pos q)})
    (hd' : Dense {q | m.reverse.LowBall (projectedPotential pos q)})
    (hl : Boundary (m.floorLevel pos r) (m.level pos r))
    (hr : Boundary (reflect (m.level pos r)) (reflect (m.floorLevel pos r))) :
    m.level pos r = m.floorLevel pos r := by
  funext p
  obtain ⟨_,hv,hm,hu,_⟩ := m.order pos r p h
  apply le_antisymm _ (hv.trans (hm.trans hu))
  apply no_gap (m.floor_continuous pos hdist h r) (m.level_continuous pos hdist h r)
    _ hl (reflected_boundary hr) _ p
  · exact fun q hq hq' => m.active_equal pos hdist hM h hd hd'
      (fun h => hq ⟨q,h⟩) (fun h => hq' ⟨q,h⟩)
  · exact fun q a b _ hab _ => m.gap_ray pos hdist h hg q a b hab

end
end FiniteRange.Games.TranslateModel
