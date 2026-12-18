import FiniteRange.Games.Assembly.LineCanonicalCost
import FiniteRange.Games.Assembly.LineQualitative

/-! L1 variant: on a positive-probability set, finite one-sided costs
with a common small-rate cutoff and finite lower centered means
suffice. The canonical rational cost recovered on the full space then
feeds the same stationary line-game theorem. -/
open Filter MeasureTheory
open scoped BigOperators
namespace FiniteRange.Games
noncomputable section
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem stationary_line_qualitative_from_positive_means
    (T U : Ω≃ᵐΩ) (hT : MeasurePreserving T μ μ) (hU : Ergodic U μ)
    (shift : ℤ→Ω→Ω) (hpos : ∀ n : ℕ, shift (n:ℤ)=T^[n])
    (hneg : ∀ n : ℕ, shift (-(n:ℤ))=T.symm^[n]) (hX6 : X6Pointwise μ)
    (hpres : ∀ k, MeasurePreserving (shift k) μ μ)
    (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (rule : Rule)
    (hdist : ∀ x y : ℤ, dist x y=|((y-x:ℤ):ℝ)|)
    {M : ℝ} (hM : 0≤M) {m : ℤ} (hm : 0<m)
    (hUpos : ∀ n : ℕ, U^[n]=shift ((n:ℤ)*m))
    (hUneg : ∀ n : ℕ, U.symm^[n]=shift (-((n:ℤ)*m)))
    {D : ℕ} (hD : 1≤D) (hmove : ∀ i j, |(q i j:ℝ)|≤D)
    (hg : Measurable g) (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    (hstatG : ∀ᵐ ω ∂μ, ∀ k x i j, g (shift k ω) x i j=g ω (x+k) i j)
    (hweak : 0<μ {ω | ∃ δ>0, ∃ K : ℤ→ℝ,
      (∀ x, 0≤K x) ∧
      (∀ θ : ℚ, 0<θ → (θ:ℝ)<δ → ∀ x,
        (latticeGame q (g ω)).resolvent rule θ x-
          (latticeGame q (g ω)).resolvent rule θ (x+m)≤K x) ∧
      ∃ B≥(0:ℝ), ∃ᶠ R : ℕ in atTop,
        (∑ k∈Finset.Icc (-(R:ℤ)) (R:ℤ), K k)≤B*((R:ℝ)+1)}) :
    ∃ h : ℝ, |h|≤M ∧ ∀ᵐ ω ∂μ,
      (∀ A≥0, ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ x : ℤ,
        |(x:ℝ)|≤A*n → |(latticeGame q (g ω)).average rule n x-h|≤ε) ∧
      (∀ A≥0, ∀ ε>0, ∀ᶠ t : ℝ in atTop, ∀ x : ℤ,
        |(x:ℝ)|≤A*t → |(latticeGame q (g ω)).discountValue rule (1/t) x-h|≤ε) := by
  let F := fun (θ : ℚ) ω => (latticeGame q (g ω)).resolvent rule θ
  let K := fun ω x => (lineCanonicalCost F m ω x).toReal
  have hTerg := line_unit_ergodic T U hT hU shift hm hpos hUpos
  obtain ⟨hmes,hstat,hbound⟩ := line_resolvent_family q g rule shift hM hg hpay hstatG
  obtain ⟨hKi,hcost,hstatK⟩ := lineCanonicalCost_integrable T hTerg hX6 shift
    (fun n => (hpos n).symm) hpres F m hM hmes hstat hbound hweak
  have hK : ∀ᵐ ω ∂μ, ∀ x, 0≤K ω x := Eventually.of_forall fun _ _ => ENNReal.toReal_nonneg
  have hKS : ∀ᵐ ω ∂μ, ∀ k x, K (shift k ω) x=K ω (x+k) :=
    hstatK.mono fun _ h k x => congrArg ENNReal.toReal (h k x)
  have hcost' : ∀ᵐ ω ∂μ, ∃ δ>0, ∀ θ : ℚ, 0<θ → (θ:ℝ)<δ → ∀ x,
      F θ ω x-F θ ω (x+m)≤K ω x := by
    filter_upwards [hcost] with ω hw
    exact ⟨1,zero_lt_one,fun θ hθ hθ' x => (hw x).2 θ hθ (by exact_mod_cast hθ')⟩
  exact stationary_line_qualitative T U hT hU shift hpos hneg hX6 q g rule K hdist hM hm
    hUpos hUneg hD hmove hg hpay hstatG hKS hKi hK hcost'

end
end FiniteRange.Games
