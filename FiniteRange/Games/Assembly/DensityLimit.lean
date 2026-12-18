import FiniteRange.Games.Assembly.HigherRank
import FiniteRange.Games.Assembly.TwoCosets
import FiniteRange.Games.DensityBoxes
import FiniteRange.Games.DensityRange

/-! G3 and G4. Coupling in the density parameter on the two
parity classes. Each fixed rule and tilt retains its own limit. -/
open MeasureTheory Filter Set
namespace FiniteRange.Games
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def DensityConclusion (μ : Measure Ω) (q : Bool → Bool → Site 2)
    (g : ℝ → Ω → PayoffField (Site 2) Bool Bool) (v : Rule → ℝ → Space 2 → ℝ) :=
  (∀ rule p, Monotone (fun θ => v rule θ p)) ∧
  (∀ rule θ, v rule θ 0 ∈ Icc (0:ℝ) 1) ∧
  (∀ rule θ p r, |v rule θ p-v rule θ r|≤Real.sqrt 2*dist p r) ∧
  (∀ rule θ, StrongDeviations μ q (g θ) rule (fun p => v rule θ p.val)) ∧
  ∀ᵐ ω ∂μ, ∀ rule θ (A : ℕ) (K : Set (Space 2)), IsCompact K → ∀ ε>0,
    (∀ᶠ n : ℕ in atTop, ∀ x : Site 2, dist (embed x) 0≤A*n → ∀ p∈K,
      |(sampleGame q (g θ) ω p).average rule n x-v rule θ p|<ε) ∧
    (∀ᶠ t : ℝ in atTop, ∀ x : Site 2, dist (embed x) 0≤A*t → ∀ p∈K,
      |(sampleGame q (g θ) ω p).discountValue rule (1/t) x-v rule θ p|<ε)

theorem density_limits (u w : Site 2) (hli : LinearIndependent ℝ (separatedAxes u w))
    (g : ℝ → Ω → PayoffField (Site 2) Bool Bool)
    (hg : ∀ θ, StandingHypotheses μ (g θ) 1)
    (hunit : ∀ θ ω x i j, g θ ω x i j∈Icc (0:ℝ) 1)
    (hm : ∀ ω x i j, Monotone (fun θ => g θ ω x i j))
    (hmove : ∀ i j, ‖embed (separatedMoves u w i j)‖=Real.sqrt 2)
    (htop : moveSpan (separatedMoves u w)=⊤)
    (a : Site 2) (hcos : ∀ x, x∈moveGroup (separatedMoves u w) ∨ x-a∈moveGroup (separatedMoves u w)) :
    ∃ v, DensityConclusion μ (separatedMoves u w) g v := by
  let q := separatedMoves u w
  have hD : 1 ≤ Real.sqrt 2 := by norm_num
  have hb (i j) : ‖embed (q i j)‖ ≤ Real.sqrt 2 := (hmove i j).le
  choose h hh using fun rule θ => separate_signs u w hli (hg θ) hD hb rule
  let lift := fun p : Space 2 => (⟨p,by rw [show moveSpan q=⊤ from htop]; trivial⟩ : moveSpan q)
  let v := fun rule θ p => h rule θ (lift p)
  have hpay (θ ω x i j) : |g θ ω x i j| ≤ 1 := by
    rw [abs_of_nonneg (hunit θ ω x i j).1]
    exact (hunit θ ω x i j).2
  obtain ⟨hmono,hlip,hev⟩ := game_density_proportional (μ:=μ) q g hm zero_le_one
    (Real.sqrt_nonneg _) hpay hb v (by
      intro rule θ p A
      filter_upwards [(hh rule θ).1.2.1] with ω hw ε he
      exact two_cosets_uniform q a hcos hw.1 (lift p) A he)
  refine ⟨v,hmono,?_,hlip,fun r θ => (hh r θ).2,hev⟩
  intro rule θ
  apply zero_tilt_unit_limit (μ:=μ) q (g θ) (hunit θ) rule
  filter_upwards [(hh rule θ).1.2.1] with ω hw
  exact (hw.2 0 (lift 0)).1

end
end FiniteRange.Games
