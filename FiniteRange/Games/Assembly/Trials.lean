import FiniteRange.Games.Assembly.TranslateEvents

/-! Products for a finite family of trials. At split n the support of
the entire past is separated from the support of trial n. This applies
to the ray and ring constructions without coordinate independence. -/
open MeasureTheory ProbabilityTheory Set
namespace FiniteRange.Games.TranslateModel
variable {X I J Ω : Type*} [AddCommGroup X] [MetricSpace X] [MeasurableSpace Ω]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} (m : TranslateModel X I J μ d)

theorem trials (E : ℕ → Set Ω) (S : ℕ → Set X) {p R : ℝ} {K : ℕ}
    (hp : 0 ≤ p) (hR : m.ρ < R) (hloc : ∀ i < K, MeasurableSet[restrictionSigma m.g (S i)] (E i))
    (hpr : ∀ i < K, μ.real (E i) ≤ p)
    (hsep : ∀ i j, i < j → j < K → ∀ x ∈ S i, ∀ y ∈ S j, R ≤ dist x y) :
    μ.real {ω | ∀ i < K, ω ∈ E i} ≤ p^K := by
  suffices h : ∀ n ≤ K, μ.real {ω | ∀ i < n, ω ∈ E i} ≤ p^n from h K le_rfl
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    let A := ⋃ i ∈ Finset.range n, S i
    have he : {ω | ∀ i < n+1, ω ∈ E i} = {ω | ∀ i < n, ω ∈ E i} ∩ E n := by
      ext ω
      exact ⟨fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩,
        fun h i hi => if ha : i=n then ha.symm ▸ h.2 else h.1 i (by omega)⟩
    have hA : MeasurableSet[restrictionSigma m.g A] {ω | ∀ i < n, ω ∈ E i} := by
      rw [show {ω | ∀ i < n, ω ∈ E i} = ⋂ i ∈ Finset.range n, E i by ext ω; simp]
      apply MeasurableSet.biInter (Finset.countable_toSet _)
      intro i hi
      have hs : S i ⊆ A := fun _ hx => mem_iUnion₂.mpr ⟨i,hi,hx⟩
      exact restrictionSigma_subset m.g hs _ (hloc i ((Finset.mem_range.mp hi).trans hn))
    have hs : SeparatedBy dist m.ρ A (S n) := by
      refine ⟨R,hR,?_⟩
      intro x hx
      obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
      exact hsep i n (Finset.mem_range.mp hi) hn x hx
    have hi := (m.indep A (S n) hs).indepSet_of_measurableSet hA (hloc n hn)
    rw [he,measureReal_def,hi.measure_inter_eq_mul,ENNReal.toReal_mul,pow_succ]
    exact mul_le_mul (ih (by omega)) (hpr n hn) measureReal_nonneg (pow_nonneg hp _)

end FiniteRange.Games.TranslateModel
