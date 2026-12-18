import FiniteRange.Games.Assembly.LowSlopes

/-! H1(i) and H9. The exceptional set for one slope in translated
coordinates is a measurable countable union of ordered pair tests. -/
open Filter MeasureTheory Set
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def spatialFailure (p : X →+ ℝ) (K : Set X) (C ε A : ℝ) (n : ℕ) (z : X) : Set Ω :=
  {ω | ∃ x, dist x 0 ≤ A*n ∧ ∃ y, dist y 0 ≤ A*n ∧ ∃ t : ℕ, y-x ∈ K ∧
    n/A ≤ t ∧ (t:ℝ) ≤ A*n ∧
    m.mean p t (y+z) ω + ε + C*dist x y/t < m.mean p t (x+z) ω}

omit [IsProbabilityMeasure μ] in
theorem spatial_law (p : X →+ ℝ) (K : Set X) (C ε A : ℝ) (n : ℕ) (z : X) :
    μ.real (m.spatialFailure p K C ε A n z) = μ.real (m.spatialFailure p K C ε A n 0) := by
  let Y := fun (f : PayoffField X I J) (t : ℕ) (x : X) =>
    ((latticeGame m.moves f).tilt p).average m.rule t x
  refine m.law (fun f a => ∃ x, dist x 0 ≤ A*n ∧ ∃ y, dist y 0 ≤ A*n ∧ ∃ t : ℕ,
    y-x ∈ K ∧ n/A ≤ t ∧ (t:ℝ) ≤ A*n ∧
      Y f t (y+a)+ε+C*dist x y/t < Y f t (x+a)) ?_ ?_ z
  · let S := fun x y : X => fun t : ℕ => {f : PayoffField X I J |
      y-x ∈ K ∧ n/A ≤ t ∧ (t:ℝ) ≤ A*n ∧ Y f t (y+0)+ε+C*dist x y/t < Y f t (x+0)}
    have hs (x y : X) (t : ℕ) : MeasurableSet (S x y t) := by
      by_cases h : y-x ∈ K ∧ n/A ≤ t ∧ (t:ℝ) ≤ A*n
      · simp only [S,h.1,h.2.1,h.2.2,true_and]
        exact measurableSet_lt
          (((m.mean_measurable id measurable_id p t (y+0)).add_const ε).add_const _)
          (m.mean_measurable id measurable_id p t (x+0))
      · have he : S x y t = ∅ := Set.eq_empty_of_forall_notMem
          (fun _ hh => h ⟨hh.1,hh.2.1,hh.2.2.1⟩)
        rw [he]
        exact MeasurableSet.empty
    have hball := m.finite 0 (A*n)
    have h := hball.measurableSet_biUnion (f:=fun x =>
      ⋃ y ∈ {y | dist y 0 ≤ A*n}, ⋃ t : ℕ, S x y t)
      (fun x _ => hball.measurableSet_biUnion (f:=fun y => ⋃ t : ℕ, S x y t)
        (fun y _ => MeasurableSet.iUnion (hs x y)))
    convert h using 1
    ext f
    simp [S,and_left_comm]
  · intro f a
    simp only [Y,add_zero,m.mean_shift]

end
end FiniteRange.Games.TranslateModel
