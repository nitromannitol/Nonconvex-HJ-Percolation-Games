import FiniteRange.Games.Assembly.ContactSplit
import FiniteRange.Games.Assembly.ContactCosts
import FiniteRange.Games.Assembly.ContactAperture

/-! H5. From a small initial contact probability and a tail estimate at
the inward tilt, obtain the same class along all later contact scales. -/
open MeasureTheory Filter
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def contactProb (p q : X →+ ℝ) (u c : ℝ) (s i : ℕ) :=
  μ.real (m.contact p q (aperture u i) c (m.D * contactAge s i) 0)

def highProb (q : X →+ ℝ) (c : ℝ) (k : ℕ) :=
  μ.real (m.hit q k (m.D*k) (Set.Ici c) 0)

theorem contact_step (p q : X →+ ℝ) {u : ℝ} (c : ℝ) (hu : 0 < u) (hu' : u < 1/4)
    (hlin : ∀ x y, q x-p x-(q y-p y) ≤ u*dist x y)
    {s : ℕ} (hs : m.ρ < s) (i : ℕ) :
    m.contactProb p q u c s (i+1) ≤ coverCost (netConstant d) d i *
      (m.contactProb p q u c s i ^ 2 + m.highProb q c (contactAge s i)) := by
  have hs' : 0 < s := by exact_mod_cast m.range_nonneg.trans_lt hs
  have hk := age_pos hs' i
  have hD := m.pos
  have hr : 0 < m.D*contactAge s i := by positivity
  have hrange : m.ρ < 3*(m.D*contactAge s i) := by
    have h₁ : (s:ℝ) ≤ contactAge s i := by exact_mod_cast age_ge s i
    nlinarith [m.one_le]
  have hR : m.D*(contactAge s (i+1):ℝ) = (contactFactor i:ℝ)*(m.D*contactAge s i) := by
    rw [contactAge,Nat.cast_mul,mul_left_comm]
  obtain ⟨hV,hN,hsmall,hgap⟩ := aperture_step hu hu' i hr hR
  have h := m.contact_split_bound p q c hu.le (aperture_bounds hu.le i).1 hV hlin
    hr hrange hN hR hsmall hgap _ hk rfl
  rw [mul_pow,← pow_mul,mul_comm d 2] at h
  exact h

theorem contact_decay {r : TailKind} (p q : X →+ ℝ) {u : ℝ} (c : ℝ)
    (hu : 0 < u) (hu' : u < 1/4)
    (hlin : ∀ x y, q x-p x-(q y-p y) ≤ u*dist x y)
    (hw : r.small atTop Nat.cast (m.highProb q c)) :
    ∀ᶠ s : ℕ in atTop, ampCost (netConstant d) d 0 * m.contactProb p q u c s 0 ≤ 1/2 →
      r.small atTop (fun i => (contactAge s i:ℝ)) (m.contactProb p q u c s) := by
  filter_upwards [contact_rate (netConstant_one d) d (fun _ => measureReal_nonneg) hw,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop m.ρ)] with s h hs
  exact h _ (fun _ => measureReal_nonneg) (m.contact_step p q c hu hu' hlin hs)

end
end FiniteRange.Games.TranslateModel
