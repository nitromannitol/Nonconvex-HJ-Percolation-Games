import FiniteRange.HJ.Symmetries
import FiniteRange.HJ.PerronSolution

noncomputable section

namespace FiniteRange.HJ

open Set Filter
open scoped Topology

variable {d : ℕ}

/-- Uniform strip continuity controls the deviation from the trace, uniformly
over the whole spatial space. Partition a time interval into short increments. -/
theorem uniform_strip_deviation {u : SpaceTime d → ℝ} {T : ℝ}
    (_hT : 0 ≤ T) (hu : UniformContinuousOn u (closedStrip d T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, 0 ≤ t → t ≤ T → |u (x,t)-u (x,0)| ≤ C := by
  obtain ⟨δ,hδ,hstep⟩ := Metric.uniformContinuousOn_iff.mp hu 1 zero_lt_one
  let r := δ/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrδ : r < δ := by dsimp [r]; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (T/r)
  have hTr : T ≤ n*r := (div_le_iff₀ hr).mp hn.le
  have hb : ∀ k : ℕ, ∀ x : Space d, ∀ t : ℝ, 0 ≤ t → t ≤ T → t ≤ k*r →
      |u (x,t)-u (x,0)| ≤ k := by
    intro k
    induction k with
    | zero =>
      intro x t ht htT htk
      have htz : t=0 := by simp at htk; linarith
      simp [htz]
    | succ k ih =>
      intro x t ht htT htk
      let s := max 0 (t-r)
      have hs : 0 ≤ s := le_max_left _ _
      have hst : s ≤ t := max_le ht (sub_le_self _ hr.le)
      have hsT := hst.trans htT
      have hsk : s ≤ k*r := by
        apply max_le (by positivity)
        push_cast at htk
        linarith
      have hts : t-s ≤ r := by
        have hh : t-r ≤ s := le_max_right _ _
        linarith
      have hdist : dist (x,t) (x,s) < δ := by
        change max (dist x x) (dist t s) < δ
        rw [dist_self, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
        exact max_lt hδ (hts.trans_lt hrδ)
      have hd := hstep (x,t) ⟨Set.mem_univ _,ht,htT⟩ (x,s) ⟨Set.mem_univ _,hs,hsT⟩ hdist
      rw [Real.dist_eq] at hd
      calc
        _ ≤ |u (x,t)-u (x,s)|+|u (x,s)-u (x,0)| := abs_sub_le _ _ _
        _ ≤ _ := by push_cast; linarith [ih x s hs hsT hsk]
  exact ⟨n,by positivity,fun x t ht htT => hb n x t ht htT (htT.trans hTr)⟩

/-- Restriction of a uniform modulus to any prescribed radius gives the
two continuity hypotheses in the full-strip comparison lemma. -/
theorem modulus_comparison_hypotheses {H : Hamiltonian d} {R : ℝ} (θp θx : Modulus)
    (hp : ∀ x p q, ‖p‖ ≤ R → ‖q‖ ≤ R → |H p x-H q x| ≤ θp ‖p-q‖)
    (hx : ∀ x y p, ‖p‖ ≤ R → |H p x-H p y| ≤ θx ‖x-y‖) :
    UniformSpatialContinuityOn H {p | ‖p‖ ≤ R} ∧
    UniformMomentumContinuityOn H {p | ‖p‖ ≤ R} := by
  have hsmall : ∀ θ : Modulus, ∀ η > (0:ℝ), ∃ δ > (0:ℝ), ∀ r, 0 ≤ r → r ≤ δ → θ r ≤ η := by
    intro θ η hη
    obtain ⟨s,hs,hnear⟩ := Metric.continuousAt_iff.mp θ.continuousAtZero η hη
    refine ⟨s/2,by positivity,?_⟩
    intro r hr hrs
    have hd : dist r 0 < s := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg hr]
      linarith
    have hh := hnear hd
    rw [θ.atZero,Real.dist_eq,sub_zero,abs_of_nonneg (θ.nonneg r hr)] at hh
    exact hh.le
  constructor
  · intro η hη
    obtain ⟨δ,hδ,hsmall'⟩ := hsmall θx η hη
    exact ⟨δ,hδ,fun p hp' x y hxy => (hx x y p hp').trans
      (hsmall' _ (norm_nonneg _) hxy.le)⟩
  · intro η hη
    obtain ⟨δ,hδ,hsmall'⟩ := hsmall θp η hη
    exact ⟨δ,hδ,fun x p q hp' hq' hpq => (hp x p q hp' hq').trans
      (hsmall' _ (norm_nonneg _) hpq)⟩

/-- D1 for two Cauchy solutions with ordered traces, if one has uniform
spatial Lipschitz bound. The diagonal growth condition is a consequence
of the strip continuity in the definition of Cauchy solution. -/
theorem cauchy_order_lipschitz {H : Hamiltonian d} {g f : Space d → ℝ}
    {u w : SpaceTime d → ℝ} {L : ℝ}
    (hL : 0 ≤ L)
    (hHx : UniformSpatialContinuityOn H {p | ‖p‖ ≤ L+1})
    (hHp : UniformMomentumContinuityOn H {p | ‖p‖ ≤ L+1})
    (hu : IsCauchySolution H g u) (hw : IsCauchySolution H f w)
    (hbase : ∀ x, g x ≤ f x)
    (hLip : (∀ t ≥ 0, SpatialLipschitz L (fun x => u (x,t))) ∨
      (∀ t ≥ 0, SpatialLipschitz L (fun x => w (x,t)))) :
    ∀ x t, 0 ≤ t → u (x,t) ≤ w (x,t) := by
  intro x t ht
  let T := t+1
  have hT : 0 < T := by dsimp [T]; linarith
  have hdom : openStrip d T ⊆ positiveTime d := fun z hz => ⟨Set.mem_univ _,hz.2.1⟩
  have huu := hu.2.2 T hT.le
  have hwu := hw.2.2 T hT.le
  obtain ⟨C,hC,hCu⟩ := uniform_strip_deviation hT.le huu
  obtain ⟨D,hD,hDw⟩ := uniform_strip_deviation hT.le hwu
  have hbound : ∀ z ∈ closedStrip d T, u z-w z ≤ C+D := by
    intro z hz
    have h₁ := (abs_le.mp (hCu z.1 z.2 hz.2.1 hz.2.2)).2
    have h₂ := (abs_le.mp (hDw z.1 z.2 hz.2.1 hz.2.2)).1
    rw [hu.2.1] at h₁
    rw [hw.2.1] at h₂
    change u (z.1,z.2)-w (z.1,z.2) ≤ C+D
    linarith [hbase z.1]
  have hsub := subsolution_restrict_open hu.1.2.1 (isOpen_openStrip d T) hdom
  have hsup := supersolution_restrict_open hw.1.2.2 (isOpen_openStrip d T) hdom
  have htrace : ∀ x, u (x,0) ≤ w (x,0) := by intro x; rw [hu.2.1,hw.2.1]; exact hbase x
  have hz : (x,t) ∈ closedStrip d T := ⟨Set.mem_univ _,ht,by dsimp [T]; linarith⟩
  have htT : t < T := by dsimp [T]; linarith
  rcases hLip with hl | hl
  · exact strip_comparison_lipschitz_sub hL hHx hHp hT huu.continuousOn.upperSemicontinuousOn
      hwu.continuousOn.lowerSemicontinuousOn hsub hsup (fun z hz => hl z.2 hz.2.1.le)
      htrace hbound (x,t) hz htT
  · exact strip_comparison_lipschitz_super hL hHx hHp hT huu.continuousOn.upperSemicontinuousOn
      hwu.continuousOn.lowerSemicontinuousOn hsub hsup (fun z hz => hl z.2 hz.2.1.le)
      htrace hbound (x,t) hz htT

/-- The globally uniformly continuous Hamiltonian version of D1, for
arbitrary uniformly continuous initial traces. -/
theorem cauchy_order_global {H : Hamiltonian d} {g f : Space d → ℝ}
    {u w : SpaceTime d → ℝ}
    (hHx : UniformSpatialContinuityOn H Set.univ)
    (hHp : UniformMomentumContinuityOn H Set.univ)
    (hu : IsCauchySolution H g u) (hw : IsCauchySolution H f w)
    (hbase : ∀ x, g x ≤ f x) :
    ∀ x t, 0 ≤ t → u (x,t) ≤ w (x,t) := by
  intro x t ht
  let T := t+1
  have hT : 0 < T := by dsimp [T]; linarith
  have hdom : openStrip d T ⊆ positiveTime d := fun z hz => ⟨Set.mem_univ _,hz.2.1⟩
  have huu := hu.2.2 T hT.le
  have hwu := hw.2.2 T hT.le
  obtain ⟨C,hC,hCu⟩ := uniform_strip_deviation hT.le huu
  obtain ⟨D,hD,hDw⟩ := uniform_strip_deviation hT.le hwu
  have hbound : ∀ z ∈ closedStrip d T, u z-w z ≤ C+D := by
    intro z hz
    have h₁ := (abs_le.mp (hCu z.1 z.2 hz.2.1 hz.2.2)).2
    have h₂ := (abs_le.mp (hDw z.1 z.2 hz.2.1 hz.2.2)).1
    rw [hu.2.1] at h₁
    rw [hw.2.1] at h₂
    change u (z.1,z.2)-w (z.1,z.2) ≤ C+D
    linarith [hbase z.1]
  have hsub := subsolution_restrict_open hu.1.2.1 (isOpen_openStrip d T) hdom
  have hsup := supersolution_restrict_open hw.1.2.2 (isOpen_openStrip d T) hdom
  have htrace : ∀ x, u (x,0) ≤ w (x,0) := by intro x; rw [hu.2.1,hw.2.1]; exact hbase x
  exact strip_comparison_global hHx hHp hT huu.continuousOn.upperSemicontinuousOn
    hwu.continuousOn.lowerSemicontinuousOn hsub hsup htrace hbound (x,t)
    ⟨Set.mem_univ _,ht,by dsimp [T]; linarith⟩ (by dsimp [T]; linarith)

/-- Time translation of a Cauchy solution gives the same equation started
from its slice, and adding a constant commutes with the equation. -/
theorem cauchy_translate {H : Hamiltonian d} {g : Space d → ℝ} {u : SpaceTime d → ℝ}
    (hu : IsCauchySolution H g u) {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    IsCauchySolution H (fun x => u (x,s)+c) (fun z => u (z.1,z.2+s)+c) := by
  let f : SpaceTime d → SpaceTime d := fun z => z+(0,s)
  have hf : UniformContinuous f := uniformContinuous_id.add uniformContinuous_const
  have hf' : ∀ z : SpaceTime d, f z = (z.1,z.2+s) := by
    intro z
    apply Prod.ext <;> simp [f]
  have hm : MapsTo f (positiveTime d) (positiveTime d) := by
    intro z hz
    rw [hf']
    exact ⟨Set.mem_univ _,add_pos_of_pos_of_nonneg hz.2 hs⟩
  have hsup := reflected_supersolution
    (subsolution_forward_translate (reflected_subsolution hu.1.2.2) hs (-c))
  refine ⟨⟨?_,subsolution_forward_translate hu.1.2.1 hs c,?_⟩,?_,?_⟩
  · have h := (hu.1.1.comp hf.continuous.continuousOn hm).add
      (continuousOn_const (c := c))
    change ContinuousOn (fun z => u (f z)+c) (positiveTime d) at h
    simpa only [hf'] using h
  · have heH : reflectedHamiltonian (reflectedHamiltonian H) = H := by
      funext p x
      simp [reflectedHamiltonian]
    rw [heH] at hsup
    have he : (fun z : SpaceTime d => -(-u (z.1,z.2+s)+(-c))) =
        fun z => u (z.1,z.2+s)+c := by funext z; ring
    rwa [he] at hsup
  · intro x; simp
  · intro T hT
    have hmaps : MapsTo f (closedStrip d T) (closedStrip d (T+s)) := by
      intro z hz
      rw [hf']
      exact ⟨Set.mem_univ _,add_nonneg hz.2.1 hs,add_le_add_left hz.2.2 s⟩
    have hc : UniformContinuous (fun v : ℝ => v+c) := uniformContinuous_id.add uniformContinuous_const
    have h := hc.comp_uniformContinuousOn ((hu.2.2 (T+s) (add_nonneg hT hs)).comp
      hf.uniformContinuousOn hmaps)
    change UniformContinuousOn (fun z => u (f z)+c) (closedStrip d T) at h
    simpa only [hf'] using h

end FiniteRange.HJ
