import FiniteRange.Shared.CommonSubsequences
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Games G2. From the two common subsequences obtain exact endpoint
limits on the full horizon and discount filters. A limit in probability
would produce a deterministic subsequence converging almost surely. -/
open Filter Topology MeasureTheory
namespace FiniteRange.Games.Counterexample

private theorem extremes {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℝ}
    (hb : ∀ᶠ i in l, 1/2 ≤ f i ∧ f i ≤ 1)
    {s t : ℕ → α} (hs : Tendsto s atTop l) (ht : Tendsto t atTop l)
    (hu : Tendsto (fun i => f (s i)) atTop (𝓝 1))
    (hd : Tendsto (fun i => f (t i)) atTop (𝓝 (1/2))) :
    liminf f l = 1/2 ∧ limsup f l = 1 := by
  have hlo := hb.mono fun _ h => h.1
  have hhi := hb.mono fun _ h => h.2
  constructor
  · apply le_antisymm
    · apply liminf_le_of_le ⟨1/2,hlo⟩
      exact fun a ha => ge_of_tendsto hd (ht.eventually ha)
    exact le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le l hhi) hlo
  apply le_antisymm
  · exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le l hlo) hhi
  apply le_limsup_of_le ⟨1,hhi⟩
  exact fun a ha => le_of_tendsto hu (hs.eventually ha)

variable {Z I J Ω : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    [MeasurableSpace Ω] {μ : Measure Ω} {G : Ω → Game Z I J}

def Oscillates (g : Game Z I J) :=
  ∀ x rule,
    (liminf (fun n => g.average rule n x) atTop = 1/2 ∧
     limsup (fun n => g.average rule n x) atTop = 1) ∧
    (liminf (fun r => g.discountValue rule r x) (𝓝[>] 0) = 1/2 ∧
     limsup (fun r => g.discountValue rule r x) (𝓝[>] 0) = 1)

def BothEndpoints (μ : Measure Ω) (G : Ω → Game Z I J) :=
  ∀ ν : ℕ → ℕ, Tendsto ν atTop atTop →
    ∀ᵐ ω ∂μ, CommonLimit (G ω) ν 1 ∧ CommonLimit (G ω) ν (1/2)

theorem BothEndpoints.oscillates (h : BothEndpoints μ G)
    (ha : ∀ ω x rule n, 0 < n →
      1/2 ≤ (G ω).average rule n x ∧ (G ω).average rule n x ≤ 1)
    (hd : ∀ ω x rule r, 0 < r → r ≤ 1 →
      1/2 ≤ (G ω).discountValue rule r x ∧ (G ω).discountValue rule r x ≤ 1) :
    ∀ᵐ ω ∂μ, Oscillates (G ω) := by
  have hr (s : ℕ → ℕ) (hs : StrictMono s) :
      Tendsto (fun n => 1/(s n:ℝ)) atTop (𝓝[>] 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop)
  filter_upwards [h id tendsto_id] with ω hω
  obtain ⟨⟨s,hs,hu⟩,t,ht,hl⟩ := hω
  intro x rule
  constructor
  · apply extremes _ hs.tendsto_atTop ht.tendsto_atTop (hu x rule).1 (hl x rule).1
    exact (eventually_gt_atTop 0).mono (ha ω x rule)
  apply extremes _ (hr s hs) (hr t ht) (hu x rule).2 (hl x rule).2
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr' hr''
  exact hd ω x rule r hr' (le_of_lt hr'')

theorem BothEndpoints.no_limit [NeZero μ] (h : BothEndpoints μ G)
    (ν : ℕ → ℕ) (hν : Tendsto ν atTop atTop) (x : Z) (rule : Rule) (e : Bool) (f : Ω → ℝ) :
    ¬ TendstoInMeasure μ (fun j ω => evaluate (G ω) rule (ν j) x e) atTop f := by
  intro hc
  obtain ⟨s,hs,hl⟩ := hc.exists_seq_tendsto_ae
  obtain ⟨ω,hω,hh⟩ := (hl.and (h (ν ∘ s) (hν.comp hs.tendsto_atTop))).exists
  have eq (a : ℝ) (ha : CommonLimit (G ω) (ν ∘ s) a) : f ω = a := by
    obtain ⟨t,ht,ht'⟩ := ha
    apply tendsto_nhds_unique (hω.comp ht.tendsto_atTop)
    cases e
    · exact (ht' x rule).1
    · exact (ht' x rule).2
  linarith [eq 1 hh.1,eq (1/2) hh.2]

end FiniteRange.Games.Counterexample
