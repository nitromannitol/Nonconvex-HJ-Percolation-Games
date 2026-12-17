import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.Linarith

/-! Strict tails and thresholds (HJ A0/A1 and Games H2).
The filter will encode the chosen rate of decay of exceptional probabilities. -/

open Filter Set
namespace FiniteRange.Shared
noncomputable section

variable {α : Type*} {F : Filter α} {X Y : α → ℝ} {a b c : ℝ}

def upper (F : Filter α) (X : α → ℝ) : ℝ := sInf {u | ∀ᶠ i in F, X i ≤ u}

def lower (F : Filter α) (X : α → ℝ) : ℝ := sSup {u | ∀ᶠ i in F, u ≤ X i}

structure TailBound (F : Filter α) (X : α → ℝ) : Prop where
  below : ∃ l, ∀ᶠ i in F, l ≤ X i
  above : ∃ u, ∀ᶠ i in F, X i ≤ u

theorem TailBound.upper_eventually (h : TailBound F X) (ha : upper F X < a) :
    ∀ᶠ i in F, X i ≤ a := by
  obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt
    (s := {u | ∀ᶠ i in F, X i ≤ u}) h.above ha
  exact Eventually.mono hb (fun _ hi => hi.trans hba.le)

theorem TailBound.lower_eventually (h : TailBound F X) (ha : a < lower F X) :
    ∀ᶠ i in F, a ≤ X i := by
  obtain ⟨b, hb, hab⟩ := exists_lt_of_lt_csSup
    (s := {u | ∀ᶠ i in F, u ≤ X i}) h.below ha
  exact Eventually.mono hb (fun _ hi => hab.le.trans hi)

variable [F.NeBot]

theorem TailBound.upper_le (h : TailBound F X) (ha : ∀ᶠ i in F, X i ≤ a) :
    upper F X ≤ a := by
  obtain ⟨b,hb⟩ := h.below
  refine csInf_le (s := {u | ∀ᶠ i in F, X i ≤ u}) ⟨b, ?_⟩ ha
  intro c hc
  obtain ⟨_, hi, hj⟩ := (hb.and hc).exists
  exact hi.trans hj

theorem TailBound.le_lower (h : TailBound F X) (ha : ∀ᶠ i in F, a ≤ X i) :
    a ≤ lower F X := by
  obtain ⟨b,hb⟩ := h.above
  refine le_csSup (s := {u | ∀ᶠ i in F, u ≤ X i}) ⟨b, ?_⟩ ha
  intro c hc
  obtain ⟨_, hi, hj⟩ := (hb.and hc).exists
  exact hj.trans hi

theorem lower_le_upper (hX : TailBound F X) (hY : TailBound F Y)
    (h : ∀ᶠ i in F, X i ≤ Y i) : lower F X ≤ upper F Y := by
  by_contra! hf
  obtain ⟨a,ha,ha'⟩ := exists_between hf
  obtain ⟨b,hb,hb'⟩ := exists_between ha'
  obtain ⟨_, hxy, hx, hy⟩ :=
    (h.and ((hX.lower_eventually hb').and (hY.upper_eventually ha))).exists
  exact hb.not_ge (hx.trans (hxy.trans hy))

theorem upper_transfer (hX : TailBound F X) (hY : TailBound F Y)
    (h : ∀ᶠ i in F, X i ≤ Y i + c) : upper F X ≤ upper F Y + c := by
  by_contra! hf
  obtain ⟨b,hb,hb'⟩ := exists_between (show upper F Y < upper F X - c by linarith)
  have := hX.upper_le (a := b+c) ((h.and (hY.upper_eventually hb)).mono
    fun _ hi => hi.1.trans (add_le_add_left hi.2 _))
  linarith

theorem lower_transfer (hX : TailBound F X) (hY : TailBound F Y)
    (h : ∀ᶠ i in F, X i ≤ Y i + c) : lower F X ≤ lower F Y + c := by
  by_contra! hf
  obtain ⟨b,hb,hb'⟩ := exists_between hf
  have := hY.le_lower (a := b-c) ((h.and (hX.lower_eventually hb')).mono
    fun _ hi => sub_le_iff_le_add.mpr (hi.2.trans hi.1))
  linarith

end
end FiniteRange.Shared
