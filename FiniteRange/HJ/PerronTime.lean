import FiniteRange.HJ.AutonomousShift

noncomputable section

namespace FiniteRange.HJ

open Set Filter
open scoped Topology

variable {d : ℕ}

/-- Delayed Perron competitor, glued to the lower barrier through t=h. -/
def delayedCompetitor (u : SpaceTime d → ℝ) (g : Space d → ℝ)
    (A h : ℝ) (z : SpaceTime d) : ℝ :=
  if h < z.2 then max (g z.1 - A * z.2) (u (z.1, z.2 - h) - A * h)
  else g z.1 - A * z.2

/-- The delayed competitor is admissible. At the joining time its upper
test also tests the lower barrier, since the values coincide there and
the delayed function is everywhere above that barrier. -/
theorem delayedCompetitor_admissible {H : Hamiltonian d} {g : Space d → ℝ}
    {u : SpaceTime d → ℝ} {A h : ℝ} (hA : 0 ≤ A) (hh : 0 ≤ h)
    (hg : Continuous g)
    (hsub : IsSubsolution H (positiveTime d) (fun z => g z.1 - A * z.2))
    (hu : PerronCandidate H (positiveTime d)
      (fun z => g z.1 - A * z.2) (fun z => g z.1 + A * z.2) u) :
    PerronCandidate H (positiveTime d)
      (fun z => g z.1 - A * z.2) (fun z => g z.1 + A * z.2)
      (delayedCompetitor u g A h) := by
  let D := positiveTime d
  let D' : Set (SpaceTime d) := {z | h < z.2}
  let lo : SpaceTime d → ℝ := fun z => g z.1 - A * z.2
  let hi : SpaceTime d → ℝ := fun z => g z.1 + A * z.2
  let v := delayedCompetitor u g A h
  let v' : SpaceTime d → ℝ := fun z => max (lo z) (u (z.1, z.2 - h) - A*h)
  have hD : IsOpen D := isOpen_univ.prod isOpen_Ioi
  have hD' : IsOpen D' := isOpen_lt continuous_const continuous_snd
  have hD'D : D' ⊆ D := fun z hz => ⟨Set.mem_univ _, hh.trans_lt hz⟩
  have htranslate := subsolution_time_translate hD hu.1 (-h) (-A*h)
  have htranslate' : IsSubsolution H D' (fun z => u (z.1, z.2 - h) - A*h) := by
    have heq : D' = {z : SpaceTime d | (z.1, z.2 + -h) ∈ D} := by
      ext z
      change h < z.2 ↔ (z.1, z.2 + -h) ∈ positiveTime d
      simp [positiveTime]
    rw [heq]
    simpa only [sub_eq_add_neg, neg_mul] using htranslate
  have hv' : IsSubsolution H D' v' :=
    subsolution_max (subsolution_restrict_open hsub hD' hD'D) htranslate'
  have hvlo : ∀ z, lo z ≤ v z := by
    intro z
    by_cases hz : h < z.2
    · change lo z ≤ if h < z.2 then max (lo z) (u (z.1,z.2-h)-A*h) else lo z
      rw [if_pos hz]
      exact le_max_left _ _
    · simp [v, delayedCompetitor, hz, lo]
  have hvhi : ∀ z ∈ D, v z ≤ hi z := by
    intro z hz
    have h0 : 0 ≤ z.2 := hz.2.le
    have hlo : lo z ≤ hi z := by
      dsimp [lo, hi]
      nlinarith [mul_nonneg hA h0]
    by_cases hzt : h < z.2
    · have hz' : (z.1, z.2 - h) ∈ D := ⟨Set.mem_univ _, sub_pos.mpr hzt⟩
      have hbound := (hu.2 _ hz').2
      change u (z.1, z.2-h) ≤ g z.1 + A*(z.2-h) at hbound
      change (if h < z.2 then max (lo z) (u (z.1,z.2-h)-A*h) else lo z) ≤ hi z
      rw [if_pos hzt]
      refine max_le hlo ?_
      dsimp [hi]
      nlinarith [mul_nonneg hA hh]
    · simpa [v, delayedCompetitor, hzt, lo] using hlo
  have hdom : ∀ z ∈ D,
      v z ≤ max (lo z) (g z.1 + A*(z.2-h) - A*h) := by
    intro z hz
    by_cases hzt : h < z.2
    · have hz' : (z.1,z.2-h) ∈ D := ⟨Set.mem_univ _, sub_pos.mpr hzt⟩
      have hb := (hu.2 _ hz').2
      change u (z.1,z.2-h) ≤ g z.1 + A*(z.2-h) at hb
      change (if h < z.2 then max (lo z) (u (z.1,z.2-h)-A*h) else lo z) ≤ _
      rw [if_pos hzt]
      exact max_le_max le_rfl (sub_le_sub_right hb _)
    · simp [v, delayedCompetitor, hzt, lo]
  let upper : SpaceTime d → ℝ := fun z => max (lo z) (g z.1 + A*(z.2-h)-A*h)
  have hupper : Continuous upper := by unfold upper lo; fun_prop
  have hlo : Continuous lo := by unfold lo; fun_prop
  have hsem : UpperSemicontinuousOn v D := by
    intro z hz
    change ∀ b : ℝ, v z < b → ∀ᶠ y in 𝓝[D] z, v y < b
    intro b hb
    rcases lt_trichotomy z.2 h with hlt | heq | hgt
    · have hvz : v z = lo z := by simp [v, delayedCompetitor, not_lt_of_ge hlt.le, lo]
      have hb' : lo z < b := by rwa [← hvz]
      have he' : ∀ᶠ y in 𝓝 z, y.2 < h :=
        continuous_snd.continuousAt (Iio_mem_nhds hlt)
      have he : ∀ᶠ y in 𝓝[D] z, y.2 < h := he'.filter_mono nhdsWithin_le_nhds
      have hh2 := ((hlo.continuousOn : ContinuousOn lo D).upperSemicontinuousOn z hz) b hb'
      filter_upwards [he, hh2] with y hy hyb
      simpa [v, delayedCompetitor, not_lt_of_ge hy.le, lo] using hyb
    · have hvz : v z = upper z := by
        simp [v, delayedCompetitor, upper, lo, heq]
      have hb' : upper z < b := by rwa [← hvz]
      have hh1 := ((hupper.continuousOn : ContinuousOn upper D).upperSemicontinuousOn z hz) b hb'
      filter_upwards [eventually_mem_nhdsWithin (a := z) (s := D), hh1] with y hy hyb
      exact (hdom y hy).trans_lt hyb
    · have hz' : z ∈ D' := hgt
      have hvz : v z = v' z := by simp [v, delayedCompetitor, v', hgt, lo]
      have hb' : v' z < b := by rwa [← hvz]
      have hh1 := (hv'.1 z hz') b hb'
      have hnh : 𝓝[D'] z = 𝓝 z := nhdsWithin_eq_nhds.mpr (hD'.mem_nhds hz')
      rw [hnh] at hh1
      have hh2' : ∀ᶠ y in 𝓝 z, h < y.2 :=
        continuous_snd.continuousAt (Ioi_mem_nhds hgt)
      have hh2 : ∀ᶠ y in 𝓝[D] z, h < y.2 := hh2'.filter_mono nhdsWithin_le_nhds
      filter_upwards [hh1.filter_mono nhdsWithin_le_nhds, hh2] with y hyb hy
      simpa [v, delayedCompetitor, v', hy, lo] using hyb
  refine ⟨⟨hsem, ?_⟩, fun z hz => ⟨hvlo z, hvhi z hz⟩⟩
  intro z hz φ hφ p r hd hm
  by_cases hgt : h < z.2
  · have hz' : z ∈ D' := hgt
    have hm' := hm.isLocalMax (hD.mem_nhds hz)
    have he : (fun y => v y - φ y) =ᶠ[𝓝 z] (fun y => v' y - φ y) := by
      have hh' : ∀ᶠ y in 𝓝 z, h < y.2 :=
        continuous_snd.continuousAt (Ioi_mem_nhds hgt)
      filter_upwards [hh'] with y hy
      simp [v, delayedCompetitor, v', hy, lo]
    exact hv'.2 z hz' φ hφ p r hd ((hm'.congr he).on D')
  · have heq : v z - φ z = lo z - φ z := by simp [v, delayedCompetitor, hgt, lo]
    have hev : (fun y => lo y - φ y) ≤ᶠ[𝓝[D] z] (fun y => v y - φ y) :=
      Eventually.of_forall fun y => sub_le_sub_right (hvlo y) (φ y)
    exact hsub.2 z hz φ hφ p r hd (Filter.EventuallyLE.isLocalMaxOn hev heq hm)

/-- Both time translates now lie below a maximal Perron subsolution,
giving the F1 time Lipschitz estimate on all positive times. -/
theorem perron_time_lipschitz {H : Hamiltonian d} {g : Space d → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hg : Continuous g)
    (hsub : IsSubsolution H (positiveTime d) (fun z => g z.1 - A * z.2))
    {u : SpaceTime d → ℝ}
    (hu : PerronCandidate H (positiveTime d)
      (fun z => g z.1 - A * z.2) (fun z => g z.1 + A * z.2) u)
    (hmax : ∀ v, PerronCandidate H (positiveTime d)
      (fun z => g z.1 - A * z.2) (fun z => g z.1 + A * z.2) v →
      ∀ z ∈ positiveTime d, v z ≤ u z)
    (x : Space d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    |u (x,s) - u (x,t)| ≤ A * |s-t| := by
  have htime : ∀ a b : ℝ, 0 < a → a ≤ b →
      |u (x,b) - u (x,a)| ≤ A * (b-a) := by
    intro a b ha hab
    let h := b-a
    have hh : 0 ≤ h := sub_nonneg.mpr hab
    have hh' : a+h = b := by dsimp [h]; ring
    have hf := perron_forward_time_bound hA hsub hu hmax x ha hh
    rw [hh'] at hf
    have hv := delayedCompetitor_admissible hA hh hg hsub hu
    have hb := hmax _ hv (x,b) ⟨Set.mem_univ _, ha.trans_le hab⟩
    have hlt : h < b := by dsimp [h]; linarith
    unfold delayedCompetitor at hb
    dsimp at hb
    rw [if_pos hlt] at hb
    have hb' := le_max_right (g x - A*b) (u (x,b-h) - A*h)
    have he : b-h = a := by dsimp [h]; ring
    rw [he] at hb hb'
    exact abs_le.mpr ⟨by linarith [hb'.trans hb], hf⟩
  by_cases hst : t ≤ s
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact htime t s ht hst
  · have hts : s ≤ t := le_of_not_ge hst
    rw [abs_sub_comm (u (x,s)), abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact htime s t hs hts

end FiniteRange.HJ
