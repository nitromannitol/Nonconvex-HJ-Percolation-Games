import FiniteRange.Games.Assembly.LineSlopeCommon

/-! L1/L5/L6. A change of the line coordinate negates every displacement
and the tested coefficient, without changing the players or the rule.
The actual evaluations transform by x↦−x, and every proportional
interval is invariant under this coordinate reflection. -/
open Filter MeasureTheory Set
namespace FiniteRange.Games
noncomputable section

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem lineTilt_coordinate_evaluation (q : I→J→ℤ) (g : ℤ→I→J→ℝ) (rule : Rule)
    (p a b : ℝ) (n : ℕ) (x : ℤ) :
    (lineTilt (fun i j => -q i j) (fun y => g (-y)) (-p)).evaluation rule a b n x=
      (lineTilt q g p).evaluation rule a b n (-x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Game.evaluation_succ,Game.evaluation_succ,Game.bellman,Game.bellman]
    congr 1
    funext i j
    rw [lineTilt_reward,lineTilt_reward]
    have hnext : (lineTilt (fun i j => -q i j) (fun y => g (-y)) (-p)).next x i j=x+ -q i j := rfl
    have hnext' : (lineTilt q g p).next (-x) i j= -x+q i j := rfl
    rw [hnext,hnext',ih,show -(x+ -q i j)= -x+q i j by ring]
    push_cast
    ring

theorem lineTilt_coordinate_average (q : I→J→ℤ) (g : ℤ→I→J→ℝ) (rule : Rule)
    (p : ℝ) (n : ℕ) (x : ℤ) :
    (lineTilt (fun i j => -q i j) (fun y => g (-y)) (-p)).average rule n x=
      (lineTilt q g p).average rule n (-x) := by
  unfold Game.average Game.total
  rw [lineTilt_coordinate_evaluation]

theorem lineTilt_coordinate_discount (q : I→J→ℤ) (g : ℤ→I→J→ℝ) (rule : Rule)
    (p rate : ℝ) (x : ℤ) :
    (lineTilt (fun i j => -q i j) (fun y => g (-y)) (-p)).discountValue rule rate x=
      (lineTilt q g p).discountValue rule rate (-x) := by
  unfold Game.discountValue Game.discountTrunc
  simp_rw [lineTilt_coordinate_evaluation]

theorem lineFixedConvergence_coordinate (q : I→J→ℤ) (g : ℤ→I→J→ℝ) (rule : Rule)
    (p h : ℝ) (hc : LineFixedConvergence (lineTilt (fun i j => -q i j) (fun y => g (-y)) (-p)) rule h) :
    LineFixedConvergence (lineTilt q g p) rule h := by
  constructor
  · intro A hA ε he
    filter_upwards [hc.1 A hA ε he] with n hn x hx
    have hh := hn (-x) (by simpa only [Int.cast_neg,abs_neg] using hx)
    rwa [lineTilt_coordinate_average,neg_neg] at hh
  · intro A hA ε he
    filter_upwards [hc.2 A hA ε he] with t ht x hx
    have hh := ht (-x) (by simpa only [Int.cast_neg,abs_neg] using hx)
    rwa [lineTilt_coordinate_discount,neg_neg] at hh

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem line_common_slope_oriented (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (rule : Rule)
    {D : ℕ} (hmove : ∀ i j, |(q i j:ℝ)|≤D) {M : ℝ} (hM : 0≤M)
    (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    (s : Set ℝ) (hdense : Dense s) (hcount : s.Countable)
    (hc : ∀ p∈s, ∃ h : ℝ,
      (∀ᵐ ω ∂μ, LineFixedConvergence (lineTilt q (g ω) p) rule h) ∨
      (∀ᵐ ω ∂μ, LineFixedConvergence (lineTilt (fun i j => -q i j) (fun y => g ω (-y)) (-p)) rule h)) :
    ∃ h : ℝ→ℝ, LipschitzWith (D:NNReal) h ∧
      ∀ᵐ ω ∂μ, LineCompactConvergence (lineTilt q (g ω)) rule h := by
  apply line_common_slope_convergence q g rule hmove hM hpay s hdense hcount
  intro p hp
  obtain ⟨h,hp⟩ := hc p hp
  exact ⟨h,hp.elim id (fun hw => hw.mono fun ω hω => lineFixedConvergence_coordinate q (g ω) rule p h hω)⟩

end
end FiniteRange.Games
