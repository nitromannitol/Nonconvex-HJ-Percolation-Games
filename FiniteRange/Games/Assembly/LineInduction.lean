import FiniteRange.Games.Assembly.LinePoint

/-! L8–L9. The horizon comparison on a dense set gives qualitative
convergence first. A simultaneous induction on the logarithmic power
then closes for all compact slope intervals and both evaluations. -/
open MeasureTheory Filter Set
namespace FiniteRange.Games
noncomputable section
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {q : I→J→ℤ} {g : Ω→PayoffField ℤ I J} {rule : Rule} {D : ℕ}
  {a : LineAction μ} {M : ℝ}

theorem LineTest.fixed (ht : LineTest μ q g rule) (hf : a.Field g M)
    (hX6 : X6Pointwise μ) (hD : 1≤D) (hm : ∀ i j, |(q i j:ℝ)|≤D) :
    ∃ v : ℝ, ∀ᵐ ω ∂μ, LineFixedConvergence (latticeGame q (g ω)) rule v := by
  obtain ⟨k,hk,both,_,C,hC,ho⟩ := ht
  have hcost : ∀ᵐ ω ∂μ, ∀ n x, (latticeGame q (g ω)).total rule n x ≤
      (latticeGame q (g ω)).total rule n (x+k)+C*|(k:ℝ)| := by
    filter_upwards [ho] with ω hw n x
    by_cases hn : 0<n
    · have hh := hw n hn x (x+k) (.inl (by omega))
      rw [add_sub_cancel_left] at hh
      exact sub_le_iff_le_add'.mp hh
    · rw [show n=0 by omega]
      simpa only [Game.total,Game.evaluation,zero_add] using mul_nonneg hC (abs_nonneg (k:ℝ))
  obtain ⟨v,_,hv⟩ := stationary_line_horizon_qualitative (a.T 1) (a.T k) (a.pres _)
    (a.erg k (by omega)) (fun j => a.T j)
    (fun n => by simpa only [mul_one] using (a.pos 1 n).symm)
    (fun n => by simpa only [mul_one] using (a.neg 1 n).symm)
    hX6 q g rule (fun _ _ => C*|(k:ℝ)|) line_distance hf.nonneg (show 0<k by omega)
    (a.pos k) (a.neg k) hD hm hf.measurable hf.bounded
    (Eventually.of_forall fun ω j x i l => by rw [hf.cov])
    (Eventually.of_forall fun _ _ _ => rfl) (fun _ => integrable_const _)
    (Eventually.of_forall fun _ _ => mul_nonneg hC (abs_nonneg _)) hcost
  exact ⟨v,hv⟩

theorem orientedLineTest.fixed {p : ℝ} (ht : orientedLineTest μ q g rule p)
    (hf : a.Field g M) (hX6 : X6Pointwise μ) (hD : 1≤D)
    (hm : ∀ i j, |(q i j:ℝ)|≤D) :
    ∃ v : ℝ, ∀ᵐ ω ∂μ, LineFixedConvergence (lineTilt q (g ω) p) rule v := by
  rcases ht with ht|ht
  · simpa only [lineTilt_as_lattice] using ht.fixed (hf.tilt q hm p) hX6 hD hm
  have hm' : ∀ i j, |((-q i j:ℤ):ℝ)|≤D := by
    intro i j
    rw [Int.cast_neg,abs_neg]; exact hm i j
  obtain ⟨v,hv⟩ := ht.fixed (hf.flip.tilt _ hm' (-p)) hX6 hD hm'
  refine ⟨v,hv.mono fun ω hw => lineFixedConvergence_coordinate q (g ω) rule p v ?_⟩
  rwa [lineTilt_as_lattice]

theorem line_strong_convergence (hf : a.Field g M) (hX6 : X6Pointwise μ)
    (hD : 1≤D) (hm : ∀ i j, |(q i j:ℝ)|≤D) (s : Set ℝ) (hd : Dense s) (hs : s.Countable)
    (ht : ∀ p∈s, orientedLineTest μ q g rule p) :
    ∃ h : ℝ→ℝ, LipschitzWith (D:NNReal) h ∧
      (∀ᵐ ω ∂μ, LineCompactConvergence (lineTilt q (g ω)) rule h) ∧
      ∀ i : ℕ, LineBoxPower μ q g rule h i ∧ LineDiscountBoxPower μ q g rule h i := by
  obtain ⟨h,hh,ha⟩ := line_common_slope_convergence q g rule hm hf.nonneg hf.bounded s hd hs
    (fun p hp => (ht p hp).fixed hf hX6 hD hm)
  have hl : LineBoxLimit μ q g rule h :=
    ha.mono fun _ hw A B ε hA hB he => (hw A B hA.le hB.le ε he).1
  have hp (i : ℕ) : LineBoxPower μ q g rule h i := by
    induction i with
    | zero =>
      have h₀ : LineStage μ q g rule h 0 := ⟨hl,fun j hj => by omega⟩
      exact line_common_slope_power q g hf.measurable hf.stationary rule hm s hd h hh 0
        (fun p hps _ he => (ht p hps).point hf hX6 hD hm h₀ he)
    | succ i ih =>
      have h₁ : LineStage μ q g rule h (i+1) := ⟨hl,fun j hj => by
        obtain rfl := Nat.succ.inj hj; exact ih⟩
      exact line_common_slope_power q g hf.measurable hf.stationary rule hm s hd h hh (i+1)
        (fun p hps _ he => (ht p hps).point hf hX6 hD hm h₁ he)
  exact ⟨h,hh,ha,fun i => ⟨hp i,(hp i).discount hm hf.nonneg hf.bounded hh⟩⟩

end
end FiniteRange.Games
