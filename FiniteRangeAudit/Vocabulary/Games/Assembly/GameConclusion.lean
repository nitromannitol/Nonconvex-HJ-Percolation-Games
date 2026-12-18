import FiniteRangeAudit.Vocabulary.Games.Assembly.LatticeModel
import FiniteRangeAudit.Vocabulary.Games.Assembly.ProportionalAE

/- Copied verbatim from `FiniteRange/Games/Assembly/GameConclusion.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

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

end
end FiniteRange.Games
