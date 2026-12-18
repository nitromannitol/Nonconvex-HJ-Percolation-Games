import FiniteRange.Games.Assembly.LatticeGap

/-! S5 and O4. A small gap at the first strong rate bounds the gap at
both slower rates. No approximation of an ordered region is needed. -/
open Filter MeasureTheory Real
namespace FiniteRange.Games
open FiniteRange.Shared
noncomputable section

def TailKind.index : TailKind → ℕ
  | .strong i => i
  | _ => 0

theorem TailKind.of_strong (r : TailKind) {f : ℕ → ℝ}
    (h : (TailKind.strong r.index).horizons.small f) : r.horizons.small f := by
  cases r with
  | strong i => exact h
  | weak =>
    obtain ⟨γ,hγ,h⟩ := h
    change γ=(0:ℕ)+1 at hγ
    exact ⟨γ,show 0 < γ by rw [hγ]; norm_num,h⟩
  | inverse =>
    have hh := (TailKind.strong_iff (T:=fun n : ℕ => (n:ℝ)) 0).mp h
    refine ⟨0,rfl,hh.change_time (φ:=id) tendsto_id one_pos ?_⟩
    filter_upwards [(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_gt_atTop 0)] with n hn
    simp only [weight,if_true,one_mul,id_eq,zero_add,pow_one]
    exact (log_le_sub_one_of_pos hn).trans (sub_le_self _ zero_le_one)

namespace TranslateModel
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} (m : TranslateModel X I J μ d)
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (pos : X →+ E)

theorem level_le_strong {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (r : TailKind) (p : E) : m.level pos r p ≤ m.level pos (.strong r.index) p := by
  have hg : r.horizons.good μ ≤ (TailKind.strong r.index).horizons.good μ :=
    Rate.good_mono fun _ => r.of_strong
  by_contra! hn
  obtain ⟨a,ha,ha'⟩ := exists_between hn
  have ht := (m.peak_tail (projectedPotential pos p) zero_le_one h
    (TailKind.strong r.index).horizons).upper_eventually ha
  exact ha'.not_ge ((m.peak_tail _ zero_le_one h r.horizons).upper_le (ht.filter_mono hg))

theorem gap_le_strong {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (r : TailKind) (p : E) :
    m.level pos r p-m.floorLevel pos r p ≤
      m.level pos (.strong r.index) p-m.floorLevel pos (.strong r.index) p := by
  exact sub_le_sub (m.level_le_strong pos h r p)
    (neg_le_neg (m.reverse.level_le_strong pos (m.reverse_pay h) r (-p)))

end TranslateModel
end
end FiniteRange.Games
