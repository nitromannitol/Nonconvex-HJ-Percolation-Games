import FiniteRange.Games.Assembly.LatticeModel
import FiniteRange.Games.Assembly.ProportionalAE

/-! G1. The event quantifies over all translates and all compact
sets in the move span. Deviations use a fixed translate and compact
set. The parameter t in the discount boxes is the reciprocal rate. -/
open MeasureTheory Filter Topology Set
namespace FiniteRange.Games
open scoped LatticeDistance
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  (rule : Rule) (h : moveSpan q → ℝ)

def CompactEvent (ω : Ω) : Prop :=
  ∀ (x : Site d) (Q : Set (moveSpan q)), IsCompact Q →
    HorizonConverges (fun p : Q => translateGame q x g ω p.val) rule 0 (fun p => h p.val) ∧
    DiscountConverges (fun p : Q => translateGame q x g ω p.val) rule 0 (fun p => h p.val)

def StartLimits (ω : Ω) : Prop :=
  ∀ (x : Site d) (p : moveSpan q),
    Tendsto (fun n => (sampleGame q g ω p.val).average rule n x) atTop (𝓝 (h p)) ∧
    Tendsto (fun l => (sampleGame q g ω p.val).discountValue rule l x) (𝓝[>] 0) (𝓝 (h p))

def GameConvergence (D : ℝ) : Prop :=
  (∀ p r, h p ≤ h r + D*dist p r) ∧
  (∀ᵐ ω ∂μ, CompactEvent q g rule h ω ∧ StartLimits q g rule h ω) ∧
  ∀ (x : Site d) (p : moveSpan q) (a : ℝ), 1 ≤ a →
    Tendsto (fun n => ∫ ω, |(sampleGame q g ω p.val).average rule n x-h p|^a ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun l => ∫ ω, |(sampleGame q g ω p.val).discountValue rule l x-h p|^a ∂μ)
      (𝓝[>] 0) (𝓝 0)

def StrongDeviations : Prop :=
  ∀ (x : Site d) (Q : Set (moveSpan q)), IsCompact Q → ∀ i : ℕ,
    let G := fun ω (p : Q) => translateGame q x g ω p.val
    let v := fun p : Q => h p.val
    (∀ A≥0, ∀ ε>0, (TailKind.strong i).small atTop Nat.cast
      (fun n : ℕ => μ.real (horizonBad G rule 0 v A ε n))) ∧
    (∀ A≥0, ∀ ε>0, (TailKind.strong i).small atTop id
      (fun t : ℝ => μ.real (discountBad G rule 0 v A ε t)))

theorem CompactEvent.starts {ω : Ω} (he : CompactEvent q g rule h ω) :
    StartLimits q g rule h ω := by
  intro x p
  obtain ⟨ha,hb⟩ := he x {p} isCompact_singleton
  let v : ({p} : Set (moveSpan q)) := ⟨p,rfl⟩
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [ha 0 le_rfl (ε/2) (half_pos hε)] with n hn
    have hh := hn v 0 (by simp)
    rw [translateGame_average,AddSubgroup.coe_zero,add_zero] at hh
    rw [Real.dist_eq]
    exact hh.trans_lt (half_lt_self hε)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [tendsto_inv_nhdsGT_zero.eventually (hb 0 le_rfl (ε/2) (half_pos hε))]
      with l hl
    have hh := hl v 0 (by simp)
    rw [translateGame_discountValue,AddSubgroup.coe_zero,add_zero,one_div,inv_inv] at hh
    rw [Real.dist_eq]
    exact hh.trans_lt (half_lt_self hε)

end
end FiniteRange.Games
