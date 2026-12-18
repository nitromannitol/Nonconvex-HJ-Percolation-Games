import FiniteRange.Games.Assembly.TailEvent
import FiniteRange.Games.Assembly.DyadicUnion
import FiniteRange.Games.Assembly.BallLevels

/-! H9. Uniform spatial covering for each horizon slab, with the
weak length chosen after the one-center test. -/
open Filter MeasureTheory Real Set Topology
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d)

include m in
theorem slab_cover {r : TailKind} {F : ℕ → X → Set Ω} {E : ℕ → ℝ → Set Ω}
    (hc : ∀ n : ℕ, 0 < n → ∀ R ω, ω ∈ E n R →
      ∃ x : X, dist x 0 ≤ R ∧ ∀ z, dist x z ≤ n → ω ∈ F n z)
    {f : ℕ → ℝ} (hn : ∀ n, 0 ≤ f n) (hf : r.small atTop Nat.cast f)
    (h : ∀ᶠ n : ℕ in atTop, ∀ z, μ.real (F n z) ≤ f n) :
    ∀ᶠ ν : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ z in r.horizons.good μ, ∀ k : ℕ,
      z.2 ∉ E (r.slab ν z.1 k) (4*exp (3*r.length ν z.1)*r.slab ν z.1 k) := by
  obtain ⟨γ,hg,hf⟩ := hf
  have hγ : ∀ᶠ ν : ℝ in 𝓝[>] (0:ℝ), ν ≤ γ ∨ r ≠ .weak := by
    by_cases hr : r = .weak
    · subst r
      change 0 < γ at hg
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hg)] with ν hν
      exact Or.inl (le_of_lt hν)
    exact Eventually.of_forall fun _ => Or.inr hr
  filter_upwards [hγ,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with ν hv hν hu
  change 0 < ν at hν
  change ν < 1 at hu
  let G := fun N k => E (r.slab ν N k) (4*exp (3*r.length ν N)*r.slab ν N k)
  have hs : r.small atTop Nat.cast (fun N : ℕ => μ.real (⋃ k, G N k)) := by
    obtain ⟨t,ht⟩ := eventually_atTop.mp h
    apply TailKind.slab_union hg hu hv hf (show 0 ≤ (d:ℝ)*3 by positivity)
      (show 0 ≤ netConstant d * 2^d by unfold netConstant; positivity)
    filter_upwards [r.slab_bounds hu,(r.start_top hu).eventually
      (eventually_ge_atTop (2*(t:ℝ))),(r.length_top hν).eventually (eventually_ge_atTop 0)]
      with N hb hs hl k
    obtain ⟨hp,_,hn',_⟩ := hb k
    have hk := le_mul_of_one_le_left (show 0 ≤ r.start ν N by unfold TailKind.start; positivity)
      (one_le_pow₀ (n:=k) one_le_two)
    let n := r.slab ν N k
    have ht' : t ≤ n := by
      exact_mod_cast (show (t:ℝ) ≤ r.slab ν N k by linarith only [hs,hn',hk])
    have hm := one_le_exp (mul_nonneg (by norm_num : (0:ℝ)≤3) hl)
    obtain ⟨S,hs',hnet⟩ := double_net m.embed m.iso (0:X)
      (by exact_mod_cast hp : 0 < (n:ℝ))
      (show 1 ≤ 2*exp (3*r.length ν N) by linarith only [hm]) rfl
    refine (cover_probability (E:=F n) S ?_ (fun z _ => ht n ht' z)).trans
      (mul_le_mul_of_nonneg_right ?_ (hn n))
    · intro ω hω
      obtain ⟨x,hx,hx'⟩ := hc n hp _ ω hω
      obtain ⟨z,hz,hz'⟩ := hnet x (by unfold n; linarith only [hx])
      exact ⟨z,hz,hx' z hz'⟩
    · rw [mul_pow,← exp_nat_mul,← mul_assoc,← mul_assoc (d:ℝ)] at hs'
      exact hs'
  rw [r.horizons.eventually_pair μ]
  apply r.horizons.mono _ hs
  exact Eventually.of_forall fun N => measureReal_mono
    (fun ω hω => by by_contra hh; exact hω fun k hk => hh (mem_iUnion.mpr ⟨k,hk⟩))
    (measure_ne_top μ _)

end
end FiniteRange.Games.TranslateModel
