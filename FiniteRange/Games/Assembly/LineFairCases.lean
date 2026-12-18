import FiniteRange.Games.Assembly.LineExteriorCommon
import FiniteRange.Games.Assembly.LineReverseEstimate
import FiniteRange.Games.Assembly.LineRecordLaw

/-! L9. The exceptional one-sided case after drift reversal is exactly
the nonzero symmetric pair. This classification respects duality. -/
open MeasureTheory
namespace FiniteRange.Games
noncomputable section
variable {I J Ω : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [MeasurableSpace Ω] {μ : Measure Ω}

def LineAdmissible (rule : Rule) (q : I→J→ℤ) (k : ℤ) (both : Prop) : Prop :=
  rule=.fair → ¬both → maxFirstMove q=0 → minFirstMove q=0 → k=1

def dualMoves (q : I→J→ℤ) : J→I→ℤ := fun j i => -q i j

theorem LineAdmissible.dual {rule : Rule} {q : I→J→ℤ} {k : ℤ} {both : Prop}
    (h : LineAdmissible rule q k both) :
    LineAdmissible rule.reflect (dualMoves q) k both := by
  intro hr hb hu hv
  have hr' : rule=.fair := by cases rule <;> simp_all only [Rule.reflect,reduceCtorEq]
  have h₁ : -(maxFirstMove q:ℝ)=(minFirstMove (dualMoves q):ℝ) := by
    have hh := (matrixValue_reflect .maxFirst (fun i j => (q i j:ℝ))).symm
    simp only [minFirstMove,dualMoves,maxMove,minMove,Int.cast_neg]
    simpa only [Rule.reflect,matrixValue,minFirstValue,finiteMax,finiteMin,
      maxFirstValue,minFirstMove,maxFirstMove,maxMove,minMove,dualMoves,Int.cast_neg] using hh
  have h₂ : -(minFirstMove q:ℝ)=(maxFirstMove (dualMoves q):ℝ) := by
    have hh := (matrixValue_reflect .minFirst (fun i j => (q i j:ℝ))).symm
    simpa only [Rule.reflect,matrixValue,minFirstValue,finiteMax,finiteMin,
      maxFirstValue,minFirstMove,maxFirstMove,maxMove,minMove,dualMoves,Int.cast_neg] using hh
  rw [hv,Int.cast_zero,neg_eq_zero] at h₁
  rw [hu,Int.cast_zero,neg_eq_zero] at h₂
  exact h hr' hb (by exact_mod_cast h₁) (by exact_mod_cast h₂)

theorem line_symmetric_moves {rule : Rule} {q : I→J→ℤ} {k : ℤ} {both : Prop}
    (h : LineAdmissible rule q k both) (hn : NeedsLineCorrection rule q k both)
    (hz : matrixValue rule (fun i j => (q i j:ℝ))=0) :
    ∃ a : ℕ, 0<a ∧ maxFirstMove q= -(a:ℤ) ∧ minFirstMove q=(a:ℤ) := by
  rw [hn.1] at hz
  change ((maxFirstMove q:ℝ)+(minFirstMove q:ℝ))/2=0 at hz
  have hle : (maxFirstMove q:ℝ)≤(minFirstMove q:ℝ) :=
    maxFirstValue_le_minFirstValue (fun i j => (q i j:ℝ))
  have he : maxFirstMove q = -minFirstMove q := by
    exact_mod_cast (show (maxFirstMove q:ℝ) = -(minFirstMove q:ℝ) by linarith only [hz])
  have hp : 0<minFirstMove q := by
    have hh : maxFirstMove q≤minFirstMove q := by exact_mod_cast hle
    by_contra! hf
    have hu : maxFirstMove q=0 := by omega
    have hv : minFirstMove q=0 := by omega
    exact hn.2.2 ⟨h hn.1 hn.2.1 hu hv,hu,hv⟩
  exact ⟨(minFirstMove q).toNat,by omega,by omega,by omega⟩

theorem lineOrder_drift (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (rule : Rule)
    {M C D : ℝ} (hM : 0≤M) (hC : 0≤C) (hD : 0≤D)
    (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M) (hmove : ∀ i j, |(q i j:ℝ)|≤D)
    {k : ℤ} (hk : 1≤k) (hs : matrixValue rule (fun i j => (q i j:ℝ))≠0)
    {both : Prop} (horder : ∀ᵐ ω ∂μ, LineOrderBound q (g ω) rule C k both) :
    ∃ B≥(0:ℝ), ∀ᵐ ω ∂μ, LineOrderBound q (g ω) rule B k True := by
  let A := 2*M/|matrixValue rule (fun i j => (q i j:ℝ))|
  let B := max C (A*(1+(k:ℝ)+D)+C*((k:ℝ)+D))
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨B,hC.trans (le_max_left _ _),?_⟩
  filter_upwards [hpay,horder] with ω hp ho n hn x z hxz
  have hf (n : ℕ) (y w : ℤ) (hy : k≤w-y) :
      (latticeGame q (g ω)).total rule n y - (latticeGame q (g ω)).total rule n w ≤
        C*((w-y:ℤ):ℝ) := by
    by_cases hn : 0<n
    · have hh := ho n hn y w (.inl hy)
      rwa [abs_of_pos (show 0<((w-y:ℤ):ℝ) by exact_mod_cast (show 0<w-y by omega))] at hh
    · rw [show n=0 by omega]
      simp only [Game.total,Game.evaluation,sub_zero]
      exact mul_nonneg hC (by exact_mod_cast (show 0≤w-y by omega))
  rcases hxz with hx|⟨_,hx⟩
  · exact (ho n hn x z (.inl hx)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hg : 1≤((x-z:ℤ):ℝ) := by exact_mod_cast (show 1≤x-z by omega)
  rw [← Int.cast_abs,abs_sub_comm,Int.cast_abs,abs_of_nonneg (zero_le_one.trans hg)]
  have hr := lattice_line_reverse_nonzero q (g ω) rule hM hC hD hp hmove hk hs hf n z x hx
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hg))
  have h₃ := mul_le_mul_of_nonneg_left hg (show 0≤A*((k:ℝ)+D)+C*((k:ℝ)+D) by positivity)
  dsimp [A] at h₃ ⊢
  linarith only [hr,h₃]

end
end FiniteRange.Games
