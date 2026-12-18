import FiniteRange.Games.Assembly.StationaryPlayers

/-! O2. Ergodicity under the group of moves, even if no individual
move acts ergodically, identifies one deterministic limit for all translates. -/
open MeasureTheory Filter Set
namespace FiniteRange.Games
noncomputable section
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}
  (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J) (rule : Rule)

def MoveErgodic (μ : Measure Ω) :=
  ∀ B : Set (PayoffField (Site d) I J), MeasurableSet B →
    (∀ z ∈ moveGroup q, ∀ᵐ ω ∂μ, translateSiteField z (g ω) ∈ B ↔ g ω ∈ B) →
    (∀ᵐ ω ∂μ, g ω ∈ B) ∨ (∀ᵐ ω ∂μ, g ω ∉ B)

omit [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] in
theorem invariant_scalar_constant (he : MoveErgodic q g μ)
    (f : PayoffField (Site d) I J → ℝ) (hf : Measurable f)
    (hinv : ∀ z ∈ moveGroup q, ∀ᵐ ω ∂μ, f (translateSiteField z (g ω))=f (g ω)) :
    ∃ c, ∀ᵐ ω ∂μ, f (g ω)=c := by
  have hd (r : ℚ) : ∀ᵐ ω ∂μ, f (g ω)<r ↔ ∀ᵐ w ∂μ, f (g w)<r := by
    rcases he (f ⁻¹' Iio (r:ℝ)) (measurableSet_lt hf measurable_const)
      (fun z hz => (hinv z hz).mono fun ω h => by simp only [mem_preimage,h]) with h|h
    · exact h.mono fun _ hw => iff_of_true hw h
    · filter_upwards [h] with ω hw
      refine iff_of_false hw (fun hh => ?_)
      obtain ⟨w,hw₁,hw₂⟩ := (h.and hh).exists
      exact hw₁ hw₂
  have hall := ae_all_iff.mpr hd
  obtain ⟨w,hw⟩ := hall.exists
  refine ⟨f (g w),hall.mono fun ω hω => ?_⟩
  rcases lt_trichotomy (f (g ω)) (f (g w)) with h|h|h
  · obtain ⟨r,hr,hr'⟩ := exists_rat_btwn h
    exact (hr'.not_gt ((hw r).mpr ((hω r).mp hr))).elim
  · exact h
  · obtain ⟨r,hr,hr'⟩ := exists_rat_btwn h
    exact (hr'.not_gt ((hω r).mpr ((hw r).mp hr))).elim

theorem stationary_value_constant (he : MoveErgodic q g μ) (hg : Measurable g)
    (hs : Stationary μ g) {D : ℝ} (ha : ∀ᵐ ω ∂μ, StationaryEvent q g rule D ω)
    (p : moveSpan q) : ∃ c, ∀ᵐ ω ∂μ, ∀ x, stationaryValue q g ω rule x p=c := by
  let f := fun w : PayoffField (Site d) I J => stationaryValue q id w rule 0 p
  have hf : Measurable f := by
    apply Measurable.limsup (f:=fun n w => (sampleGame q id w p.val).average rule n 0)
    intro n
    exact (measurable_evaluation (fun x i j => x+q i j) _
      (tiltedPayoff_measurable q p.val id measurable_id) rule 1 1 n 0).div_const _
  have ht (x : Site d) (ω : Ω) :
      f (translateSiteField x (g ω))=stationaryValue q g ω rule x p := by
    unfold f stationaryValue
    congr 1
    funext n
    change (sampleGame q (fun ω y => g ω (y+x)) ω p.val).evaluation rule 1 1 n 0/n=_
    rw [evaluation_translate,zero_add]
    rfl
  obtain ⟨c,hc⟩ := invariant_scalar_constant q g he f hf (fun z hz => by
    filter_upwards [ha] with ω hw
    rw [ht,(hw 0).2.1 z (by simpa using hz)]
    rfl)
  refine ⟨c,ae_all_iff.mpr fun x => ?_⟩
  have hm : ∀ᵐ w ∂μ.map g, f w=c :=
    (ae_map_iff hg.aemeasurable (measurableSet_eq_fun hf measurable_const)).mpr hc
  rw [← hs x] at hm
  exact (ae_of_ae_map ((translateSiteField_measurable x).comp hg).aemeasurable hm).mono
    (fun ω h => (ht x ω).symm.trans h)

theorem stationary_ergodic_convergence (he : MoveErgodic q g μ) (hg : Measurable g)
    (hs : Stationary μ g) {D : ℝ} (hD : 0≤D) (ha : ∀ᵐ ω ∂μ, StationaryEvent q g rule D ω) :
    ∃ h : moveSpan q → ℝ, (∀ p r, h p ≤ h r+D*dist p r) ∧
      ∀ᵐ ω ∂μ, CompactEvent q g rule h ω ∧ StartLimits q g rule h ω := by
  obtain ⟨s,hc,hd⟩ := TopologicalSpace.exists_countable_dense (moveSpan q)
  letI : Countable s := hc.to_subtype
  choose v hv using fun p : s => stationary_value_constant q g rule he hg hs ha p.val
  have hall := ha.and (ae_all_iff.mpr hv)
  obtain ⟨w,hw,hw'⟩ := hall.exists
  let V := fun ω x => stationaryValue q g ω rule x
  have cont (ω : Ω) (hω : StationaryEvent q g rule D ω) (x : Site d) : Continuous (V ω x) := by
    apply LipschitzWith.continuous (K:=⟨D,hD⟩)
    apply LipschitzWith.of_dist_le_mul
    intro p r
    rw [Real.dist_eq]
    have h₁ := (hω x).1 p r
    have h₂ := (hω x).1 r p
    rw [dist_comm] at h₂
    change |stationaryValue q g ω rule x p-stationaryValue q g ω rule x r| ≤ D*dist p r
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂]
  refine ⟨V w 0,(hw 0).1,?_⟩
  filter_upwards [hall] with ω hω
  have hcomp : CompactEvent q g rule (V w 0) ω := by
    intro x Q hQ
    have ht : EqOn (V ω x) (V w 0) s :=
      fun p hp => (hω.2 ⟨p,hp⟩ x).trans (hw' ⟨p,hp⟩ 0).symm
    have hh : V w 0 = V ω x :=
      funext fun p => (ht.closure (cont ω hω.1 x) (cont w hw 0) (hd p)).symm
    rw [hh]
    exact (hω.1 x).2.2 Q hQ
  exact ⟨hcomp,CompactEvent.starts q g rule _ hcomp⟩

end
end FiniteRange.Games
