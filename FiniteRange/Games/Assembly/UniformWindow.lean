import FiniteRange.Games.Assembly.SlabCover
import FiniteRange.Games.Assembly.BallTransfer

/-! H9. Transfer a fixed-slope bound to every age in a slab.
The bound is uniform in the center, chosen before observing the field. -/
open Filter MeasureTheory Real Set
namespace FiniteRange.Games
open FiniteRange.Shared
noncomputable section

theorem rapid_later_half {f : ℕ → ℝ} {γ : ℝ} (hg : 0 ≤ γ)
    (hf : Rapid atTop (fun n : ℕ => TailKind.weight γ n) f) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 1/2*(N:ℝ) ≤ n → f n ≤ exp (-A*TailKind.weight γ N) := by
  obtain ⟨c,hc,hl⟩ := TailKind.weight_lower hg
  obtain ⟨t,ht⟩ := eventually_atTop.mp (hf (A/c) (by positivity))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hl,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*(t:ℝ))),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2*log 2))] with N hN hp hsize hlog n hn
  have hn' : t ≤ n := by
    exact_mod_cast (show (t:ℝ) ≤ n by linarith only [hsize,hn])
  have hh := log_le_log (by positivity : 0 < (N:ℝ)/2)
    (show (N:ℝ)/2 ≤ n by linarith only [hn])
  rw [log_div (by positivity) (by norm_num)] at hh
  change 2*log 2 ≤ log N at hlog
  have hc' := hN n (by linarith only [hlog,hh,log_nonneg one_le_two])
  refine (ht n hn').trans (exp_le_exp.mpr ?_)
  have h := mul_le_mul_of_nonneg_left hc' (div_pos hA hc).le
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne'] at h
  linarith only [h]

namespace TranslateModel
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem upper_window (pos : X →+ E) (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (p : E) (r : TailKind) {ε : ℝ} (he : 0 < ε) :
    ∃ f : ℕ → ℝ, (∀ n, 0 ≤ f n) ∧ r.small atTop Nat.cast f ∧
      ∀ᶠ N : ℕ in atTop, ∀ z, μ.real (m.window (projectedPotential pos p)
        1 4 N N (m.level pos r p+ε) z) ≤ f N := by
  let P := projectedPotential pos p
  let u := m.level pos r p
  let F := fun N : ℕ => m.window P 1 4 N N (u+ε)
  let f := fun N => ⨆ z, μ.real (F N z)
  have hle (N : ℕ) (z : X) : μ.real (F N z) ≤ f N :=
    le_ciSup (f:=fun x => μ.real (F N x)) ⟨1,by rintro _ ⟨x,rfl⟩; exact measureReal_le_one⟩ z
  refine ⟨f,fun n => measureReal_nonneg.trans (hle n 0),?_,Eventually.of_forall hle⟩
  obtain ⟨K,hK⟩ := m.window_bound P (add_nonneg hM (mul_nonneg m.pos.le (norm_nonneg p)))
    (h.mono fun _ hω => m.projected_payoff pos hdist p hω) one_pos
    (by norm_num : (0:ℝ)<4) (half_pos he)
  obtain ⟨γ,hg,hf⟩ := m.above_level pos p h (by norm_num : (1:ℝ) ≤ 2)
    (show m.level pos r p < u+ε/2 from lt_add_of_pos_right _ (half_pos he))
  refine ⟨γ,hg,?_⟩
  intro A hA
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hK,
    rapid_later_half (TailKind.nonneg hg) hf (show 0 < A+K by positivity),
    (TailKind.weight_top tendsto_natCast_atTop_atTop (TailKind.nonneg hg)).eventually
      (eventually_ge_atTop 1)] with N hk ht hw
  refine ciSup_le fun z => ?_
  unfold F
  rw [show u+ε=u+ε/2+ε/2 by ring]
  refine (hk N (u+ε/2) _ (exp_pos _).le ?_ z).trans (absorb_count hw (Nat.cast_nonneg K) A)
  intro n hn _
  apply le_trans _ (ht n hn)
  exact measureReal_mono (fun _ ⟨x,hx,hv⟩ =>
    ⟨x,hx.trans (by linarith only [hn]),hv⟩) (measure_ne_top μ _)

end TranslateModel
end
end FiniteRange.Games
