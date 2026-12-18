import FiniteRange.Games.Assembly.RecordCover
import FiniteRange.Games.Assembly.HorizonTransfer

/-! H6. A small initial contact probability forces an upper tail
on all sufficiently large proportional balls at the original slope. -/
open MeasureTheory Filter Real
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem upper_from_contact_decay {r : TailKind} (p q : X →+ ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hlin : ∀ x y, q x-p x-(q y-p y) ≤ u*dist x y)
    {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |((m.game ω).tilt p).reward x i j| ≤ M)
    (c : ℝ) {s : ℕ} (hs : 4 ≤ s)
    (hc : r.small atTop (fun i => (contactAge s i:ℝ)) (m.contactProb p q u c s))
    {η : ℝ} (hη : 0 < η) :
    r.small atTop Nat.cast (fun N : ℕ => μ.real (m.hit p N N (Set.Ioi (c+η)) 0)) := by
  have hs' : 0 < s := by omega
  have hh := netConstant_one d
  have hpos := zero_lt_one.trans_le hh
  have htop : Tendsto (fun i => (contactAge s i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (age_top hs')
  have hw : r.small atTop (fun i => (contactAge s i:ℝ))
      (fun i => costConst (netConstant d) d * ageLog s i ^ (8*d) * m.contactProb p q u c s i) := by
    simpa only [rpow_natCast,ageLog] using hc.log_cost htop
      (fun _ => measureReal_nonneg)
      (show 0 < costConst (netConstant d) d by unfold costConst; positivity)
      (by positivity : 0 ≤ ((8*d:ℕ):ℝ))
  apply bracket_rate hs hw
  filter_upwards [record_window s hη m.D M c] with i hi
  intro N hl hu'
  exact (m.record_cover p q hu hlin hM hpay c η hs' i N
    ((age_pos hs' _).trans_le hl) hu' (hi N hl)).trans
    (mul_le_mul_of_nonneg_right (cost_log_bound _ _ hs i) measureReal_nonneg)

theorem upper_from_rare_contacts {r : TailKind} (p q : X →+ ℝ) {u : ℝ}
    (hu : 0 < u) (hu' : u < 1/4) (hlin : ∀ x y, q x-p x-(q y-p y) ≤ u*dist x y)
    {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |((m.game ω).tilt p).reward x i j| ≤ M)
    (c : ℝ) (hw : r.small atTop Nat.cast (m.highProb q c))
    (hinit : ∃ᶠ s in atTop, ampCost (netConstant d) d 0 * m.contactProb p q u c s 0 ≤ 1/2)
    {η : ℝ} (hη : 0 < η) :
    r.small atTop Nat.cast (fun N : ℕ => μ.real (m.hit p N N (Set.Ioi (c+η)) 0)) := by
  obtain ⟨s,h₀,hs,h⟩ := (hinit.and_eventually ((eventually_ge_atTop 4).and
    (m.contact_decay p q c hu hu' hlin hw))).exists
  exact m.upper_from_contact_decay p q hu.le hlin hM hpay c hs (h h₀) hη

end
end FiniteRange.Games.TranslateModel
