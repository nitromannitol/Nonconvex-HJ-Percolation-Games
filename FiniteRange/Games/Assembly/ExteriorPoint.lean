import FiniteRange.Games.Assembly.UniformWindow

/-! H9. One fixed slope, on every proportional box starting at
the moving exterior cutoff. -/
open Filter MeasureTheory Real Set Topology
namespace FiniteRange.Games
open FiniteRange.Shared
noncomputable section

theorem TailKind.slab_exists (r : TailKind) {ν : ℝ} (hu : ν < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℕ, r.start ν N ≤ t →
      ∃ k : ℕ, (r.slab ν N k:ℝ) ≤ t ∧ (t:ℝ) ≤ 4*r.slab ν N k := by
  filter_upwards [r.slab_bounds hu,(r.start_top hu).eventually (eventually_gt_atTop 0)]
    with N hb hs t ht
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_div hs).mpr ht) (one_lt_two : (1:ℝ)<2)
  rw [pow_succ] at hk'
  exact ⟨k,(hb k).2.1.trans ((le_div_iff₀ hs).mp hk),
    by linarith only [(div_lt_iff₀ hs).mp hk',(hb k).2.2.1]⟩

namespace TranslateModel
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ExteriorAt (r : TailKind) (ν : ℝ) (N t : ℕ) (x : X) :=
  r.start ν N ≤ t ∧ dist x 0 ≤ exp (3*r.length ν N)*t

theorem exterior_upper (pos : X →+ E) (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (p : E) (r : TailKind) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ ν : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ z in r.horizons.good μ, ∀ t x,
      ExteriorAt r ν z.1 t x →
        m.mean (projectedPotential pos p) t x z.2 ≤ m.level pos r p+ε := by
  obtain ⟨f,hn,hf,hh⟩ := m.upper_window pos hdist hM h p r he
  let P := projectedPotential pos p
  let u := m.level pos r p+ε
  let G := fun n : ℕ => fun R : ℝ => m.window P 1 4 n R u 0
  have hc : ∀ n : ℕ, 0 < n → ∀ R ω, ω ∈ G n R →
      ∃ x : X, dist x 0 ≤ R ∧ ∀ a, dist x a ≤ n → ω ∈ m.window P 1 4 n n u a := by
    rintro n _ R ω ⟨t,ht,ht',x,hx,hx'⟩
    exact ⟨x,hx,fun a ha => ⟨t,ht,ht',x,ha,hx'⟩⟩
  filter_upwards [m.slab_cover hc hn hf hh,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)] with ν hν hu
  have hs : ∀ᶠ z in r.horizons.good μ, ∀ t : ℕ, r.start ν z.1 ≤ t →
      ∃ k : ℕ, (r.slab ν z.1 k:ℝ) ≤ t ∧ (t:ℝ) ≤ 4*r.slab ν z.1 k :=
    r.horizons.of_eventually μ (P:=fun N _ => ∀ t : ℕ, r.start ν N ≤ t → ∃ k : ℕ, (r.slab ν N k:ℝ) ≤ t ∧ (t:ℝ) ≤ 4*r.slab ν N k) ((r.slab_exists hu).mono fun _ h _ => h)
  filter_upwards [hν,hs] with z hz hslab t x hx
  obtain ⟨k,hk,hk'⟩ := hslab t hx.1
  by_contra! hbad
  apply hz k
  refine ⟨t,by rwa [one_mul],hk',x,hx.2.trans ?_,hbad⟩
  linarith only [mul_le_mul_of_nonneg_left hk' (exp_pos (3*r.length ν z.1)).le]

end TranslateModel
end
end FiniteRange.Games
