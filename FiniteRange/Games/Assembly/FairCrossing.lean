import FiniteRange.Games.Assembly.SteepTie
import FiniteRange.Games.Assembly.LinePlan

/-! L9 zero displacement pair: an excessive height drop across one bond
causes optimal Max plans for both orders to avoid crossing that bond.
This uses only the one-sided height modulus and the bounded payment. -/
namespace FiniteRange.Games
noncomputable section

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem zero_moves_safe (q : I → J → ℤ) (hu : maxFirstMove q=0) (hv : minFirstMove q=0) :
    (∃ i, ∀ j, 0≤q i j) ∧ ∀ j, ∃ i, 0≤q i j := by
  let i := argmax (fun i => (minMove (q i):ℝ))
  have hi : minMove (q i)=0 := hu
  refine ⟨⟨i,fun j => hi ▸ minMove_le (q i) j⟩,?_⟩
  intro j
  let i := argmax (fun i => (q i j:ℝ))
  have hh := minMove_le (fun j => maxMove (fun i => q i j)) j
  change minFirstMove q ≤ q i j at hh
  rw [hv] at hh
  exact ⟨i,hh⟩

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
/-- At a site near the bond x|x+1, every nonnegative displacement has
strictly better continuation-plus-payment than a crossing displacement. -/
theorem crossing_strict (q : I → J → ℤ) (g : ℤ → I → J → ℝ) (W : ℤ → ℝ)
    {D x y : ℤ} (hD : 0≤D) (hy₁ : x+1≤y) (_hy₂ : y≤x+D)
    {M C : ℝ} (_hM : 0≤M) (hC : 0≤C) (hpay : ∀ x i j, |g x i j|≤M)
    (hmove : ∀ i j, |q i j|≤D)
    (horder : ∀ x z : ℤ, x<z → W z-W x≤C*((z-x:ℤ):ℝ))
    (hdrop : 2*M+3*C*(D:ℝ)<W x-W (x+1))
    (i j : I) (a b : J) (hcross : y+q i a≤x) (hsafe : 0≤q j b) :
    g y i a-W (y+q i a)<g y j b-W (y+q j b) := by
  have hcrossD := (abs_le.mp (hmove i a)).1
  have hsafeD := (abs_le.mp (hmove j b)).2
  have hleft : W x-W (y+q i a)≤C*(D:ℝ) := by
    by_cases he : y+q i a=x
    · rw [he,sub_self]; positivity
    · exact (horder _ _ (by omega)).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show x-(y+q i a)≤D by omega)) hC)
  have hright : W (y+q j b)-W (x+1)≤C*(2*(D:ℝ)) := by
    by_cases he : y+q j b=x+1
    · rw [he,sub_self]; positivity
    · have hh := horder (x+1) (y+q j b) (by omega)
      have hdist : ((y+q j b-(x+1):ℤ):ℝ)≤2*(D:ℝ) := by exact_mod_cast (show y+q j b-(x+1)≤2*D by omega)
      exact hh.trans (mul_le_mul_of_nonneg_left hdist hC)
  nlinarith [(abs_le.mp (hpay y i a)).2,(abs_le.mp (hpay y j b)).1]

/-- Both stationary optimal plans avoid the excessive-drop crossing. -/
theorem fair_plans_no_cross (q : I → J → ℤ) (g : ℤ → I → J → ℝ) (W : ℤ → ℝ)
    {D x y : ℤ} (hD : 0≤D) (hy₁ : x+1≤y) (hy₂ : y≤x+D)
    {M C : ℝ} (hM : 0≤M) (hC : 0≤C) (hpay : ∀ x i j, |g x i j|≤M)
    (hmove : ∀ i j, |q i j|≤D)
    (horder : ∀ x z : ℤ, x<z → W z-W x≤C*((z-x:ℤ):ℝ))
    (hdrop : 2*M+3*C*(D:ℝ)<W x-W (x+1))
    (hu : maxFirstMove q=0) (hv : minFirstMove q=0) :
    (∀ j, x<y+q ((latticeGame q g).planFirst W y) j) ∧
    ∀ j, x<y+q ((latticeGame q g).planSecond W y j) j := by
  obtain ⟨⟨i,hi⟩,hcol⟩ := zero_moves_safe q hu hv
  let P := fun i j => g y i j-W (y+q i j)
  let i₁ := (latticeGame q g).planFirst W y
  change (∀ j, x<y+q i₁ j) ∧ _
  constructor
  · intro j
    by_contra! hj
    have hmin : P i₁ j ≥ finiteMin (P i) :=
      (le_finiteMax (fun i => finiteMin (P i)) i).trans (finiteMin_le (P i₁) j)
    let j' := argmin (P i)
    have hh := crossing_strict q g W hD hy₁ hy₂ hM hC hpay hmove horder hdrop i₁ i j j' hj (hi j')
    exact (not_lt_of_ge hmin) hh
  · intro j
    by_contra! hj
    obtain ⟨i',hi'⟩ := hcol j
    let i₂ := (latticeGame q g).planSecond W y j
    change y+q i₂ j≤x at hj
    have hmax := le_argmax (fun i => P i j) i'
    have hh := crossing_strict q g W hD hy₁ hy₂ hM hC hpay hmove horder hdrop i₂ i' j j hj hi'
    exact (not_lt_of_ge hmax) hh

end
end FiniteRange.Games
