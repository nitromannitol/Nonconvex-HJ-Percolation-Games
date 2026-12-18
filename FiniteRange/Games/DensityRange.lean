import FiniteRange.Games.DensityBoxes

/-! G3 and G4: nonnegative unit-bounded rewards imply that the actual
zero-tilt limiting density functions take values in the unit interval. -/

open MeasureTheory Filter Topology Set

namespace FiniteRange.Games

noncomputable section

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}

theorem Game.total_nonnegative {X : Type*} (G : Game X I J) (rule : Rule)
    (hpay : ∀ x i j, 0≤G.reward x i j) (n : ℕ) (x : X) : 0≤G.total rule n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change 0≤matrixValue rule (fun i j => 1*G.reward x i j+1*G.total rule n (G.next x i j))
    rw [← matrixValue_const (I := I) (J := J) rule 0]
    apply matrixValue_mono
    intro i j
    simpa only [one_mul] using add_nonneg (hpay x i j) (ih (G.next x i j))

theorem zero_tilt_unit_limit (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (hpay : ∀ ω x i j, g ω x i j∈Icc (0:ℝ) 1) (rule : Rule) (v : ℝ)
    (hconv : ∀ᵐ ω ∂μ, Tendsto (fun n => (sampleGame q g ω 0).average rule n 0) atTop (𝓝 v)) :
    v∈Icc (0:ℝ) 1 := by
  obtain ⟨ω,hω⟩ := hconv.exists
  have hr (x : Site d) (i : I) (j : J) : (sampleGame q g ω 0).reward x i j=g ω x i j := by
    change g ω x i j-linearPotential 0 (q i j)=g ω x i j
    simp [linearPotential]
  have hbound : ∀ᶠ n : ℕ in atTop, (sampleGame q g ω 0).average rule n 0∈Icc (0:ℝ) 1 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h₁ := (sampleGame q g ω 0).total_nonnegative rule (fun x i j => by rw [hr]; exact (hpay ω x i j).1) n 0
    have h₂ := (sampleGame q g ω 0).average_bound rule (fun x i j => by
      rw [hr,abs_of_nonneg (hpay ω x i j).1]
      exact (hpay ω x i j).2) hn 0
    exact ⟨div_nonneg h₁ (Nat.cast_nonneg _),(abs_le.mp h₂).2⟩
  exact isClosed_Icc.mem_of_tendsto hω hbound

theorem densityField_unit (θ : ℝ) (ω : Site 2→ℝ) (x : Site 2) (i j : Bool) :
    densityField θ ω x i j∈Icc (0:ℝ) 1 := by
  simp only [densityField,densityPayment]
  split <;> norm_num

theorem edgeDensityField_unit (θ : ℝ) (ω : EdgeLabels) (x : Site 2) (i j : Bool) :
    edgeDensityField θ ω x i j∈Icc (0:ℝ) 1 := by
  simp only [edgeDensityField]
  split <;> norm_num

end
end FiniteRange.Games
