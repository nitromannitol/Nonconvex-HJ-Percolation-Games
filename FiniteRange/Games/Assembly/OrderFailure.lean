import FiniteRange.Games.Assembly.BasisGap

/-! At unit horizon scale and zero tilt even qualitative ordered
comparison fails in every comparison basis. -/
open MeasureTheory Filter Topology
namespace FiniteRange.Games.Counterexample
variable {d : ℕ} {p : unitInterval} {w : ℕ → ℕ} {ι : Type*}

theorem ordered_separation (h₁₀ : X10CriticalRectangles p w) (h₁₃ : X13SublinearWidth w)
    (f : Site (d+2)) :
    Tendsto (fun m : ℕ => ‖embed ((6*roundedWidth (w m)) • f)‖ / ((12*m:ℕ):ℝ))
      atTop (𝓝 0) := by
  have h := (width_ratio_zero w h₁₃ h₁₀.width_tendsto).mul_const (‖embed f‖/2)
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards with m
  have he : embed ((6*roundedWidth (w m)) • f) = (6*roundedWidth (w m)) • embed f :=
    map_nsmul (siteEmbedHom (d+2)) _ _
  rw [he,← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg (by positivity)]
  push_cast
  ring

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

def OrderedBad (b : Module.Basis ι ℤ (Site (d+2)))
    (G : BondField (Site (d+2)) → Game (Site (d+2)) I J) (rule : Rule) (C : ℝ) (n : ℕ) :=
  {ω | ∃ x : Site (d+2), (∀ i, 0 ≤ b.repr x i) ∧ ‖embed x‖ ≤ (n:ℝ) ∧
    1/8 + C * ‖embed x‖ / n < (G ω).average rule n 0 - (G ω).average rule n x}

def OrderFailure (p : unitInterval) (G : BondField (Site (d+2)) → Game (Site (d+2)) I J)
    (b : Module.Basis ι ℤ (Site (d+2))) :=
  ∃ c > (0:ℝ), ∀ rule C, ∃ᶠ n : ℕ in atTop, c ≤ (bondLaw (Site (d+2)) p).real
    (OrderedBad b G rule C n)

theorem plane_order_failure (h₁₀ : X10CriticalRectangles p w) (h₁₂ : X12CrossingUpper p w)
    (h₁₃ : X13SublinearWidth w) (b : Module.Basis ι ℤ (Site (d+2))) :
    OrderFailure p (game (planeJump d)) b := by
  classical
  obtain ⟨i,hi⟩ := exists_transverse b
  obtain ⟨c,hc,he⟩ := ordered_test_gap h₁₀ h₁₂ (b i) hi
  refine ⟨c,hc,?_⟩
  intro rule C
  have ht := ordered_separation h₁₀ h₁₃ (b i)
  have ht' := ht.const_mul C
  rw [mul_zero] at ht'
  rw [frequently_atTop]
  intro N
  obtain ⟨M,hM⟩ := eventually_atTop.mp (he.and ((ht.eventually (gt_mem_nhds zero_lt_one)).and
    (ht'.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8)))))
  let m := 2*(N+M+1)
  have hm : 0 < m := by unfold m; omega
  have heven : Even (m:ℤ) := by unfold m; push_cast; exact even_two_mul _
  obtain ⟨hp,hb,hsmall⟩ := hM m (by unfold m; omega)
  refine ⟨12*m,by unfold m; omega,(hp heven).trans ?_⟩
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  refine ⟨(6*roundedWidth (w m)) • b i,?_,?_,?_⟩
  · intro j
    rw [map_nsmul,b.repr_self,Finsupp.smul_apply]
    by_cases h : i = j <;> simp [h]
  · exact ((div_lt_one (by positivity : (0:ℝ) < ((12*m:ℕ):ℝ))).mp hb).le
  rw [mul_div_assoc]
  exact lt_of_lt_of_le (by linarith only [hsmall] : _ < (1:ℝ)/4) (hω rule)

theorem planar_order_failure (h₁₀ : X10CriticalRectangles p w) (h₁₂ : X12CrossingUpper p w)
    (h₁₃ : X13SublinearWidth w) (b : Module.Basis ι ℤ (Site 2)) :
    OrderFailure p planarGame b := plane_order_failure h₁₀ h₁₂ h₁₃ b

theorem extended_order_failure (h₁₀ : X10CriticalRectangles p w) (h₁₂ : X12CrossingUpper p w)
    (h₁₃ : X13SublinearWidth w) (b : Module.Basis ι ℤ (Site (d+2))) :
    OrderFailure p (extendedGame d) b := by
  simpa only [OrderFailure,OrderedBad,Game.average,Game.total,
    extendedGame_evaluation d _ _ zero_le_one] using plane_order_failure h₁₀ h₁₂ h₁₃ b

end FiniteRange.Games.Counterexample
