import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Probability.Independence.Basic

/-! X8. The joint law of a random counting measure on arbitrary measurable
sets is determined by its one-set marginals and independence on disjoint sets. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace FiniteRange.Shared
noncomputable section
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {N M : Ω → Measure X}

def DisjointCounts (μ : Measure Ω) (N : Ω → Measure X) :=
  ∀ (ι : Type) [Fintype ι] (B : ι → Set X), (∀ i, MeasurableSet (B i)) →
    Pairwise (Function.onFun Disjoint B) → iIndepFun (fun i ω => N ω (B i)) μ

omit [IsProbabilityMeasure μ] in
theorem finite_count_law (hN : ∀ B, MeasurableSet B → Measurable (fun ω => N ω B))
    (hM : ∀ B, MeasurableSet B → Measurable (fun ω => M ω B))
    (hn : DisjointCounts μ N) (hm : DisjointCounts μ M)
    (he : ∀ B, MeasurableSet B → μ.map (fun ω => N ω B) = μ.map (fun ω => M ω B))
    {ι : Type} [Fintype ι] (A : ι → Set X) (ha : ∀ i, MeasurableSet (A i)) :
    μ.map (fun ω i => N ω (A i)) = μ.map (fun ω i => M ω (A i)) := by
  classical
  let B := fun s : Set ι => ⋂ i, if i ∈ s then A i else (A i)ᶜ
  have hb (s) : MeasurableSet (B s) := by
    apply MeasurableSet.iInter
    intro i
    split
    · exact ha _
    · exact (ha _).compl
  have hmem (x : X) (s : Set ι) : x ∈ B s ↔ s = {i | x ∈ A i} := by
    simp only [B,mem_iInter]
    constructor
    · intro hx
      ext i
      specialize hx i
      split at hx <;> simp_all only [mem_setOf_eq,mem_compl_iff]
    · rintro rfl i
      by_cases hi : x ∈ A i <;> simp [hi]
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro s t hst
    exact Set.disjoint_left.mpr fun x hs ht =>
      hst (((hmem x s).mp hs).trans ((hmem x t).mp ht).symm)
  have hcell : μ.map (fun ω s => N ω (B s)) = μ.map (fun ω s => M ω (B s)) := by
    rw [(hn _ B hb hd).map_fun_eq_pi_map (fun s => (hN _ (hb s)).aemeasurable),
      (hm _ B hb hd).map_fun_eq_pi_map (fun s => (hM _ (hb s)).aemeasurable)]
    exact congrArg Measure.pi (funext fun s => he _ (hb s))
  let f := fun (v : Set ι → ℝ≥0∞) (i : ι) => ∑' s : {s : Set ι // i ∈ s}, v s
  have hf : Measurable f := by
    apply measurable_pi_lambda
    intro i
    exact Measurable.tsum fun s => measurable_pi_apply _
  have hrec (ν : Measure X) (i : ι) : f (fun s => ν (B s)) i = ν (A i) := by
    have hu : A i = ⋃ s : {s : Set ι // i ∈ s}, B s := by
      ext x
      simp only [mem_iUnion,hmem]
      exact ⟨fun hx => ⟨⟨_,hx⟩,rfl⟩,fun ⟨s,hs⟩ => (show i ∈ {j | x ∈ A j} from hs ▸ s.property)⟩
    rw [hu]
    have hp : Pairwise (Function.onFun Disjoint (fun s : {s : Set ι // i ∈ s} => B s)) :=
      fun _ _ h => hd (Subtype.val_injective.ne h)
    exact (measure_iUnion hp (fun s => hb s) (μ := ν)).symm
  have heq := congrArg (fun ν : Measure (Set ι → ℝ≥0∞) => ν.map f) hcell
  rw [Measure.map_map hf (measurable_pi_lambda _ fun s => hN _ (hb s)),
    Measure.map_map hf (measurable_pi_lambda _ fun s => hM _ (hb s))] at heq
  have hv (ν : Measure X) : f (fun s => ν (B s)) = fun i => ν (A i) := funext (hrec ν)
  simpa only [Function.comp_def,hv] using heq

theorem count_law (hN : ∀ B, MeasurableSet B → Measurable (fun ω => N ω B))
    (hM : ∀ B, MeasurableSet B → Measurable (fun ω => M ω B))
    (hn : DisjointCounts μ N) (hm : DisjointCounts μ M)
    (he : ∀ B, MeasurableSet B → μ.map (fun ω => N ω B) = μ.map (fun ω => M ω B))
    {ι : Type} (A : ι → Set X) (ha : ∀ i, MeasurableSet (A i)) :
    μ.map (fun ω i => N ω (A i)) = μ.map (fun ω i => M ω (A i)) := by
  have h₁ := (measurable_pi_lambda _ (fun i => hN _ (ha i))).aemeasurable (μ := μ)
  have h₂ := (measurable_pi_lambda _ (fun i => hM _ (ha i))).aemeasurable (μ := μ)
  apply (map_eq_iff_forall_finset_map_restrict_eq (X := fun i ω => N ω (A i))
    (Y := fun i ω => M ω (A i)) h₁ h₂).mpr
  intro I
  exact finite_count_law hN hM hn hm he (fun i : I => A i) (fun i => ha i)

end
end FiniteRange.Shared
