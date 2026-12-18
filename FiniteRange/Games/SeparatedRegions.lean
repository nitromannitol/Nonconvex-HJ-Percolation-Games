import FiniteRange.Games.LayerLocality

/-! S3/O2: a family of regions with uniform pairwise spatial separation
has jointly independent restriction sigma fields. Independence of each
region from the union of previous regions is used in the finite test. -/

open MeasureTheory ProbabilityTheory

namespace FiniteRange.Games

noncomputable section

variable {Ω X I J A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem separated_regions_independent [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] (g : Ω → PayoffField X I J) (distFn : X → X → ℝ)
    {ρ r : ℝ} (hr : ρ<r)
    (hdep : ∀ S T : Set X, SeparatedBy distFn ρ S T → Indep (restrictionSigma g S) (restrictionSigma g T) μ)
    (regions : A → Set X) (hsep : ∀ i j, i≠j → ∀ x∈regions i, ∀ y∈regions j, r≤distFn x y) :
    iIndep (fun i => restrictionSigma g (regions i)) μ := by
  classical
  apply (iIndep_iff _ _).mpr
  intro s E hE
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let S := regions i
    let T := ⋃ j∈s, regions j
    have hST : SeparatedBy distFn ρ S T := by
      refine ⟨r,hr,?_⟩
      intro x hx y hy
      obtain ⟨j,hy⟩ := Set.mem_iUnion.mp hy
      obtain ⟨hj,hy'⟩ := Set.mem_iUnion.mp hy
      exact hsep i j (fun h => hi (h ▸ hj)) x hx y hy'
    have hleft := hE i (Finset.mem_insert_self _ _)
    have hright : MeasurableSet[restrictionSigma g T] (⋂ j∈s,E j) := by
      apply Finset.measurableSet_biInter
      intro j hj
      have hsub : regions j⊆T := fun y hy => Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,hy⟩⟩
      exact restrictionSigma_subset g hsub _ (hE j (Finset.mem_insert_of_mem hj))
    have h := (Indep_iff _ _ _).mp (hdep S T hST) (E i) (⋂ j∈s,E j) hleft hright
    rw [Finset.set_biInter_insert,Finset.prod_insert hi,h,ih (fun j hj => hE j (Finset.mem_insert_of_mem hj))]

end
end FiniteRange.Games
