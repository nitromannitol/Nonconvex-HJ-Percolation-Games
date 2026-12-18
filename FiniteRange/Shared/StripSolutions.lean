import FiniteRange.HJ.CauchyFamily

/-! HJ §2.5. Uniqueness even in the larger class of continuous solutions
with bounded deviation from the trace on each strip. -/
open Set
namespace FiniteRange.HJ
variable {d : ℕ} {Ω : Type*} {H : Ω → Hamiltonian d} {S : Ω → Evolution d}
    {g f : Space d → ℝ} {u w : SpaceTime d → ℝ}

structure StripSolution (F : Hamiltonian d) (g : Space d → ℝ) (u : SpaceTime d → ℝ) : Prop where
  equation : IsViscositySolution F (positiveTime d) u
  trace : ∀ x, u (x,0) = g x
  cont : ∀ T ≥ 0, ContinuousOn u (closedStrip d T)
  bounded : ∀ T ≥ 0, ∃ C : ℝ, ∀ z ∈ closedStrip d T, |u z-g z.1| ≤ C

theorem strip_of_cauchy {F : Hamiltonian d} (h : IsCauchySolution F g u) :
    StripSolution F g u := by
  refine ⟨h.1,h.2.1,fun T hT => (h.2.2 T hT).continuousOn,?_⟩
  intro T hT
  obtain ⟨C,_,hc⟩ := uniform_strip_deviation hT (h.2.2 T hT)
  refine ⟨C,fun z hz => ?_⟩
  rw [← h.2.1]
  exact hc z.1 z.2 hz.2.1 hz.2.2

theorem strip_solution_order (h : UniformMomentumModulus H) (ω : Ω)
    (hu : StripSolution (H ω) g u) (hw : StripSolution (H ω) f w)
    (hbase : ∀ x, g x ≤ f x) {L : ℝ} (hL : 0 ≤ L)
    (hlip : (∀ t ≥ 0, SpatialLipschitz L (fun x => u (x,t))) ∨
      (∀ t ≥ 0, SpatialLipschitz L (fun x => w (x,t))))
    (x : Space d) (t : ℝ) (ht : 0 ≤ t) : u (x,t) ≤ w (x,t) := by
  let T := t+1
  have hT : 0 < T := by unfold T; linarith
  have ht' : t < T := by unfold T; linarith
  have hz : (x,t) ∈ closedStrip d T := ⟨mem_univ _,ht,ht'.le⟩
  have hdom : openStrip d T ⊆ positiveTime d := fun z hz => ⟨mem_univ _,hz.2.1⟩
  obtain ⟨hHx,hHp⟩ := uniform_modulus_comparison h ω hL
  obtain ⟨C,hC⟩ := hu.bounded T hT.le
  obtain ⟨D,hD⟩ := hw.bounded T hT.le
  have hbound (z) (hz : z ∈ closedStrip d T) : u z-w z ≤ C+D := by
    linarith [(abs_le.mp (hC z hz)).2,(abs_le.mp (hD z hz)).1,hbase z.1]
  have htrace (y) : u (y,0) ≤ w (y,0) := by rw [hu.trace,hw.trace]; exact hbase _
  have hsub := subsolution_restrict_open hu.equation.2.1 (isOpen_openStrip d T) hdom
  have hsup := supersolution_restrict_open hw.equation.2.2 (isOpen_openStrip d T) hdom
  have huc := (hu.cont T hT.le).upperSemicontinuousOn
  have hwc := (hw.cont T hT.le).lowerSemicontinuousOn
  rcases hlip with hl | hl
  · exact strip_comparison_lipschitz_sub hL hHx hHp hT huc hwc hsub hsup
      (fun z hz => hl z.2 hz.2.1.le) htrace hbound (x,t) hz ht'
  exact strip_comparison_lipschitz_super hL hHx hHp hT huc hwc hsub hsup
    (fun z hz => hl z.2 hz.2.1.le) htrace hbound (x,t) hz ht'

theorem CauchyFamily.strip_unique (hS : CauchyFamily H S) (X9 : ApproximationX9 d)
    (hm : UniformMomentumModulus H) (ω : Ω) (hg : UniformContinuous g)
    (hu : StripSolution (H ω) g u) (x : Space d) (t : ℝ) (ht : 0 ≤ t) :
    u (x,t) = S ω t g x := by
  by_contra hn
  let δ := |u (x,t)-S ω t g x|/3
  have hδ := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨f,P,hP,hf,hfg⟩ := X9 g hg δ (by unfold δ; positivity)
  obtain ⟨L,_,hL,_,hsp,_⟩ := hS.bound P hP
  have hf' := spatialLipschitz_uniformContinuous hP hf
  have shift (c : ℝ) :
      StripSolution (H ω) (fun y => f y + c) (fun z => S ω z.2 f z.1 + c) := by
    have hsol := hS.solves ω _ hf'
    have htr : (fun y => S ω 0 f y + c) = (fun y => f y + c) := by
      rw [(hS.semigroup ω).1 f hf']
    have h' := cauchy_translate hsol (s := 0) le_rfl c
    exact strip_of_cauchy (by simpa only [add_zero,htr] using h')
  have hlo := strip_solution_order hm ω (shift (-δ)) hu
    (fun y => by linarith [(abs_le.mp (hfg y)).2]) hL
    (Or.inl fun s hs => spatialLipschitz_add_const (hsp ω _ hf s hs) _) x t ht
  have hhi := strip_solution_order hm ω hu (shift δ)
    (fun y => by linarith [(abs_le.mp (hfg y)).1]) hL
    (Or.inr fun s hs => spatialLipschitz_add_const (hsp ω _ hf s hs) _) x t ht
  have hclose := abs_le.mp (hS.contraction ω f g hf' hg δ hfg x t ht)
  have habs : |u (x,t)-S ω t g x| ≤ 2*δ := abs_le.mpr ⟨by linarith,by linarith⟩
  unfold δ at habs
  linarith

end FiniteRange.HJ
