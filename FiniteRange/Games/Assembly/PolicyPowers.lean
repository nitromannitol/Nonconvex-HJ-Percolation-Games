import FiniteRange.Games.Assembly.ExponentialConclusion
import FiniteRange.Games.Assembly.ExponentialRate
import FiniteRange.Games.Stationarity

/-! L7. Both G1 deviation conclusions give every fixed-site power,
uniformly in the site by joint translation invariance. -/
open MeasureTheory Filter Real FiniteRange.Shared
namespace FiniteRange.Games
open scoped LatticeDistance
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {q : I → J → Site d} {g : Ω → PayoffField (Site d) I J} {M : ℝ}
  {rule : Rule} {v : moveSpan q → ℝ}

theorem deviation_site_strong
    (ht : StrongDeviations μ q g rule v ∨ ExponentialDeviations q μ g rule v)
    (p : moveSpan q) {ε : ℝ} (he : 0<ε) :
    (TailKind.strong 0).small atTop Nat.cast
      (fun n => μ.real {ω | ε < |(sampleGame q g ω p.val).average rule n 0-v p|}) := by
  let Q := ({p} : Set (moveSpan q))
  let G := fun ω (r : Q) => translateGame q 0 g ω r.val
  let E := fun n => horizonBad G rule 0 (fun r => v r.val) 0 ε n
  have hc : IsCompact Q := isCompact_singleton
  have hE : (TailKind.strong 0).small atTop Nat.cast (fun n => μ.real (E n)) := by
    rcases ht with h|h
    · exact (h 0 Q hc 0).1 0 le_rfl ε he
    obtain ⟨c,C,hc,hC,hb⟩ := (h 0 Q hc).1 0 le_rfl ε he
    apply stretched_strong tendsto_natCast_atTop_atTop 0 hC hc one_pos
    simpa only [Real.rpow_one] using hb
  apply (TailKind.strong 0).horizons.mono _ hE
  refine Eventually.of_forall fun n => measureReal_mono ?_
  intro ω hw
  refine ⟨⟨p,rfl⟩,0,by simp,?_⟩
  simp only [G,translateGame_average,AddSubgroup.coe_zero,add_zero]
  exact hw

theorem deviation_site_powers (hg : StandingHypotheses μ g M)
    (ht : StrongDeviations μ q g rule v ∨ ExponentialDeviations q μ g rule v)
    (p : moveSpan q) (ε : ℝ) (he : 0<ε) (P : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Site d,
      μ.real {ω | ε < |(sampleGame q g ω p.val).average rule n x-v p|} ≤ 1/(n:ℝ)^P := by
  have h := (TailKind.strong_iff 0).mp (deviation_site_strong ht p he)
  filter_upwards [h ((P:ℝ)+1) (by positivity),eventually_ge_atTop 1] with n hn hn1 x
  let S := {z : ℝ | ε < |z-v p|}
  have hs : MeasurableSet S := measurableSet_lt measurable_const
    ((measurable_id.sub measurable_const).abs)
  have hid := (average_stationary μ q g hg.measurable hg.stationary p.val rule n 0 x).measure_mem_eq hs
  rw [zero_add] at hid
  have heq : μ.real {ω | ε < |(sampleGame q g ω p.val).average rule n x-v p|} =
      μ.real {ω | ε < |(sampleGame q g ω p.val).average rule n 0-v p|} :=
    congrArg ENNReal.toReal hid.symm
  rw [heq]
  apply hn.trans
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn1
  rw [pow_one,one_div,← exp_log (pow_pos (zero_lt_one.trans_le hn') P),← exp_neg,log_pow]
  apply exp_le_exp.mpr
  linarith only [log_nonneg hn']

end
end FiniteRange.Games
