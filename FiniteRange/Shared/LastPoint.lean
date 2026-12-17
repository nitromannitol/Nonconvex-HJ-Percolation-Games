import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Bases
import Mathlib.Tactic.Linarith

/-! The last-point argument, HJ G8 and Games H10. No convexity is needed once
the two boundary statements are available. -/

open Set Filter Topology
namespace FiniteRange.Shared

variable {E : Type*} [TopologicalSpace E] {V U : E → ℝ} {a b : ℝ}

/-- A plateau level is attained on a nonempty open set. -/
def Plateau (f : E → ℝ) (c : ℝ) : Prop := ∃ x, ∀ᶠ y in 𝓝 x, f y = c

theorem countable_plateau [TopologicalSpace.SeparableSpace E] (f : E → ℝ) :
    {c | Plateau f c}.Countable := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense E
  refine (hs.image f).mono ?_
  rintro c ⟨x,hx⟩
  obtain ⟨y, hy, hys⟩ := mem_closure_iff_nhds.mp (hd x) {y | f y = c} hx
  exact ⟨y,hys,hy⟩

theorem between_nonplateau [TopologicalSpace.SeparableSpace E] (f : E → ℝ)
    (hab : a < b) : ∃ c, a < c ∧ c < b ∧ ¬ Plateau f c := by
  by_contra! h
  exact hab.not_ge (Cardinal.Real.Ioo_countable_iff.mp ((countable_plateau f).mono
    (fun c hc => h c hc.1 hc.2)))

/-- A continuous path crossing all compact sets, expressed without an ambient norm. -/
def Escapes (γ : ℝ → E) : Prop := ∀ K, IsCompact K → ∀ᶠ t in atTop, γ t ∉ K

private theorem later_interior {γ : ℝ → E} (hc : Continuous γ) {s : Set E} {t : ℝ}
    (h : γ t ∈ interior s) : ∃ r, t < r ∧ γ r ∈ s := by
  have hn : ∀ᶠ r in 𝓝[>] t, γ r ∈ s :=
    (hc.continuousAt.eventually (mem_interior_iff_mem_nhds.mp h)).filter_mono
      nhdsWithin_le_nhds
  exact ((show ∀ᶠ r in 𝓝[>] t, t < r from self_mem_nhdsWithin).and hn).exists

private theorem last_time {s : Set ℝ} (hs : IsClosed s) (hne : s.Nonempty)
    (hb : ∀ᶠ t in atTop, t ∉ s) : ∃ t ∈ s, ∀ r ∈ s, r ≤ t := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 hb
  have hu : BddAbove s := ⟨b, fun r hr => le_of_not_gt fun h => hb r h.le hr⟩
  exact ⟨sSup s, hs.csSup_mem hne hu, fun _ hr => le_csSup hu hr⟩

theorem later_frontier [T2Space E] {γ : ℝ → E} (hc : Continuous γ) (he : Escapes γ)
    {K : Set E} (hK : IsCompact K) {t : ℝ} (ht : γ t ∈ interior K) :
    ∃ r, t < r ∧ γ r ∈ frontier K := by
  obtain ⟨s, hts, hs⟩ := later_interior hc ht
  obtain ⟨r, hr, hm⟩ := last_time (hK.isClosed.preimage hc) ⟨s,hs⟩ (he K hK)
  refine ⟨r, hts.trans_le (hm s hs), subset_closure hr, ?_⟩
  intro hi
  obtain ⟨u, hu, hu'⟩ := later_interior hc hi
  exact hu.not_ge (hm u hu')

def GapBody (V U : E → ℝ) (p : E) (a b : ℝ) : Prop :=
  ∃ K : Set E, IsCompact K ∧ p ∈ interior K ∧ ∀ q ∈ frontier K, V q ≤ a ∧ b ≤ U q

theorem no_gap [T2Space E] [TopologicalSpace.SeparableSpace E]
    (hv : Continuous V) (hu : Continuous U)
    (active : ∀ p, ¬ Plateau V (V p) → ¬ Plateau U (U p) → V p = U p)
    (left : ∀ p a b, a < b → ¬ Plateau V a → V p = a → b < U p → GapBody V U p a b)
    (right : ∀ p a b, a < b → ¬ Plateau U b → V p < a → U p = b → GapBody V U p a b)
    (escape : ∀ p a b, V p < a → a < b → b < U p → ∃ γ : ℝ → E,
      Continuous γ ∧ γ 0 = p ∧ Escapes γ ∧ ∀ᶠ t in atTop, ¬ (V (γ t) ≤ a ∧ b ≤ U (γ t)))
    (p : E) : U p ≤ V p := by
  by_contra! hp
  obtain ⟨a,hpa,ha,hna⟩ := between_nonplateau V hp
  obtain ⟨b,hab,hbp,hnb⟩ := between_nonplateau U ha
  obtain ⟨γ,hc,h0,he,hout⟩ := escape p a b hpa hab hbp
  let s := {q | V q ≤ a ∧ b ≤ U q}
  have hs : IsClosed s := (isClosed_le hv continuous_const).inter
    (isClosed_le continuous_const hu)
  have hmem : γ 0 ∈ s := h0.symm ▸ (show p ∈ s from ⟨hpa.le,hbp.le⟩)
  obtain ⟨t, ht, hm⟩ := last_time (hs.preimage hc) ⟨0,hmem⟩ hout
  change V (γ t) ≤ a ∧ b ≤ U (γ t) at ht
  have body : GapBody V U (γ t) a b := by
    rcases ht.1.eq_or_lt with h | h
    · rcases ht.2.eq_or_lt with k | k
      · have hk := active (γ t) (h.symm ▸ hna) (k ▸ hnb)
        exact False.elim (hab.ne (h.symm.trans (hk.trans k.symm)))
      exact left _ _ _ hab hna h k
    rcases ht.2.eq_or_lt with k | k
    · exact right _ _ _ hab hnb h k.symm
    have hn : γ t ∈ interior s :=
      mem_interior_iff_mem_nhds.mpr (mem_of_superset (inter_mem
        ((isOpen_lt hv continuous_const).mem_nhds h)
        ((isOpen_lt continuous_const hu).mem_nhds k))
          (fun _ hx => ⟨hx.1.le,hx.2.le⟩))
    obtain ⟨r, hr, hr'⟩ := later_interior hc hn
    exact False.elim (hr.not_ge (hm r hr'))
  obtain ⟨K,hK,hi,hbd⟩ := body
  obtain ⟨r, hr, hr'⟩ := later_frontier hc he hK hi
  exact hr.not_ge (hm r (hbd _ hr'))

end FiniteRange.Shared
