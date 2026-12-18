import FiniteRange.Games.Assembly.LineExteriorLaw

/-! L8. For large radii a single choice of scale factor separates
the smaller contact and the full exterior test. -/
open Set MeasureTheory ProbabilityTheory Filter
namespace FiniteRange.Games
noncomputable section
variable {I J Ω : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def lineContact (q : I→J→ℤ) (g : Ω → PayoffField ℤ I J) (rule : Rule)
    (D c C : ℝ) (k : ℤ) (both : Prop) (R : ℝ) (y : ℤ) : Set Ω :=
  {ω | ∃ W, (latticeGame q (g ω)).IsLineContact rule D c R y
    (fun x z => k≤z-x ∨ (both ∧ k≤x-z)) (fun x z => C*|((z-x:ℤ):ℝ)|) W}

def lineExteriorBad (q : I→J→ℤ) (g : Ω → PayoffField ℤ I J) (rule : Rule)
    (h : ℝ→ℝ) (D A ξ γ τ R : ℝ) : Set Ω :=
  {ω | LineExteriorGood (latticeGame q (g ω)) rule h D A ξ γ τ R}ᶜ

def lineRadiusBall (R : ℝ) : Finset ℤ := Finset.Icc (-⌊R⌋) ⌊R⌋

theorem lineRadiusBall_mem (R : ℝ) (x : ℤ) : x∈lineRadiusBall R ↔ dist x 0≤R := by
  rw [lineRadiusBall,Finset.mem_Icc,← abs_le,Int.dist_eq,Int.cast_zero,sub_zero,
    ← Int.cast_abs,Int.le_floor]

theorem lineContact_local (q : I→J→ℤ) (g : Ω → PayoffField ℤ I J) (rule : Rule)
    {D : ℝ} (hmove : ∀ i j, |(q i j:ℝ)|≤D) (c : ℝ) {C : ℝ} (hC : 0≤C) (k : ℤ)
    (both : Prop) {R : ℝ} (hR : 0≤R) :
    MeasurableSet[restrictionSigma g (lineRadiusBall R : Set ℤ)]
      (lineContact q g rule D c C k both R 0) :=
  lineContact_measurable_restriction (fun x i j => x+q i j) g rule
    (line_move_distance q hmove) c R hR 0 _ _ (fun _ _ _ => mul_nonneg hC (abs_nonneg _))
    (lineRadiusBall R) (lineRadiusBall_mem R)

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem line_independent (q : I→J→ℤ) (g : Ω → PayoffField ℤ I J)
    (hdep : FiniteRangeDependence dist μ g) (rule : Rule) (h : ℝ→ℝ)
    {D : ℝ} (hD : 0≤D) (hmove : ∀ i j, |(q i j:ℝ)|≤D) (c : ℝ) {C : ℝ} (hC : 0≤C)
    (k : ℤ) (both : Prop) (A ξ : ℝ) {γ : ℝ} (hγ : 0<γ) (τ : ℝ) :
    ∃ L : ℝ, 1<L ∧ ∀ᶠ R : ℝ in atTop,
      IndepSet (lineExteriorBad q g rule h D A ξ γ τ R)
        (lineContact q g rule D c C k both (R/L) 0) μ := by
  obtain ⟨ρ,_,hd⟩ := hdep
  let L := max 2 (4/γ)
  have hl : 1<L := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hl₀ := zero_lt_one.trans hl
  have hgl : 4≤L*γ := (div_le_iff₀ hγ).mp (le_max_right _ _)
  refine ⟨L,hl,?_⟩
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (4*(ρ+1)/γ)] with R hR hr
  have hsmall : R/L≤γ*R/4 := (div_le_iff₀ hl₀).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right hgl hR])
  have hsep : SeparatedBy dist ρ {x : ℤ | γ*R/2≤|(x:ℝ)|} (lineRadiusBall (R/L) : Set ℤ) := by
    refine ⟨ρ+1,by linarith,?_⟩
    intro x hx y hy
    change γ*R/2≤|(x:ℝ)| at hx
    have ht := dist_triangle x y 0
    rw [Int.dist_eq x 0,Int.cast_zero,sub_zero] at ht
    linarith only [hx,ht,(lineRadiusBall_mem _ y).mp hy,hsmall,(div_le_iff₀ hγ).mp hr]
  exact (hd _ _ hsep).indepSet_of_measurableSet
    (line_exterior_restriction q g rule h hD hmove A ξ γ τ R).compl
    (lineContact_local q g rule hmove c hC k both (div_nonneg hR hl₀.le))

end
end FiniteRange.Games
