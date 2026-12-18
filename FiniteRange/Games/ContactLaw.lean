import FiniteRange.Games.ContactClosed
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi

/-! H4: contact event measurability in the restriction sigma-field of
the doubled dependence ball, with the Euclidean lattice specialization. -/

open Set MeasureTheory

namespace FiniteRange.Games

noncomputable section

variable {X Ω I J : Type*} [PseudoMetricSpace X]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Finite payoff restriction; outside its support the extension is zero. -/
def extendPayoff (S : Finset X) (g : ↥S → I → J → ℝ) : PayoffField X I J := by
  classical
  exact fun x i j => if h : x ∈ S then g ⟨x,h⟩ i j else 0

omit [PseudoMetricSpace X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem extendPayoff_continuous (S : Finset X) (x : X) (i : I) (j : J) :
    Continuous (fun g : ↥S → I → J → ℝ => extendPayoff S g x i j) := by
  classical
  unfold extendPayoff
  split
  · exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply _))
  · exact continuous_const

omit [PseudoMetricSpace X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem restrictPayoff_measurable (S : Finset X) (g : Ω → PayoffField X I J) :
    @Measurable Ω (↥S → I → J → ℝ) (restrictionSigma g (S : Set X)) inferInstance
      (fun ω x => g ω x) := by
  letI : MeasurableSpace Ω := restrictionSigma g (S : Set X)
  change Measurable (fun ω (x : ↥S) => g ω x)
  apply measurable_pi_iff.mpr
  intro x
  rw [measurable_iff_comap_le]
  exact le_iSup (fun x : (S : Set X) => MeasurableSpace.comap (fun ω => g ω x) inferInstance) x

/-- The contact existence event is measurable in the sigma-field generated
by exactly the site vectors in the doubled-radius ball. -/
theorem contactEvent_measurable_restriction (next : X → I → J → X)
    (g : Ω → PayoffField X I J) (rule : Rule) {D : ℝ} (hD₀ : 0 ≤ D)
    (hD : ∀ x i j, dist (next x i j) x ≤ D)
    (p q : X → ℝ) (v c R lower : ℝ) (hR : 0 ≤ R) (hlower : lower ≤ 0)
    (center : X) (centers support : Finset X)
    (hcenters : ∀ y, y ∈ centers ↔ dist y center ≤ R)
    (hsupport : ∀ x, x ∈ support ↔ dist x center ≤ 2*R)
    (hcone : ∀ y ∈ centers, ∀ z, dist z y ≤ R →
      lower ≤ q z-p z-(q y-p y)-v*dist z y ∧ q z-p z-(q y-p y)-v*dist z y ≤ R) :
    MeasurableSet[restrictionSigma g (support : Set X)]
      {ω | (Game.mk (g ω) next).contactEvent rule D p q v c R center} := by
  classical
  let E : Set (↥support → I → J → ℝ) := {f |
    (Game.mk (extendPayoff support f) next).contactEvent rule D p q v c R center}
  let F (y : ↥centers) : Set (↥support → I → J → ℝ) := {f |
    ∃ W, (Game.mk (extendPayoff support f) next).IsContact rule D p q v c R y W}
  have hF (y : ↥centers) : IsClosed (F y) :=
    contactAt_closed next (extendPayoff support) (extendPayoff_continuous support) rule hD₀ hD
      p q v c R lower hR hlower y (hcone y y.property)
  have hE : IsClosed E := by
    rw [show E = ⋃ y : ↥centers, F y by
      ext f
      simp only [E,F,Game.contactEvent,mem_setOf_eq,mem_iUnion]
      constructor
      · rintro ⟨y,hy,W,hW⟩
        exact ⟨⟨y,(hcenters y).mpr hy⟩,W,hW⟩
      · rintro ⟨y,W,hW⟩
        exact ⟨y,(hcenters y).mp y.property,W,hW⟩]
    exact isClosed_iUnion_of_finite hF
  have he : {ω | (Game.mk (g ω) next).contactEvent rule D p q v c R center} =
      (fun ω (x : ↥support) => g ω x) ⁻¹' E := by
    ext ω
    have hc := (Game.mk (g ω) next).contactEvent_local
      (Game.mk (extendPayoff support (fun x => g ω x)) next) rule hD₀ hD (fun _ _ _ => rfl)
      p q v c R hR center (fun x hx i j => by
        have hx' := (hsupport x).mpr hx
        change g ω x i j = extendPayoff support (fun y => g ω y) x i j
        simp [extendPayoff,hx'])
    exact hc
  rw [he]
  exact restrictPayoff_measurable support g hE.measurableSet

/-- Closed Euclidean balls on the integer lattice are finite. -/
theorem latticeBall_finite {d : ℕ} (center : Site d) (R : ℝ) :
    {x : Site d | dist (embed x) (embed center) ≤ R}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt R
  have hfin : {x : Site d | ∀ i, x i ∈ Icc (center i-(N:ℤ)) (center i+(N:ℤ))}.Finite :=
    Set.Finite.pi' (fun i => Set.finite_Icc _ _)
  apply hfin.subset
  intro x hx
  intro i
  have hcoord := (PiLp.norm_apply_le (embed x-embed center) i).trans
    (show ‖embed x-embed center‖ ≤ R by rwa [← dist_eq_norm])
  change |(x i:ℝ)-(center i:ℝ)| ≤ R at hcoord
  have hbounds := abs_le.mp hcoord
  exact ⟨by exact_mod_cast (show (center i:ℝ)-N ≤ x i by linarith),
    by exact_mod_cast (show (x i:ℝ) ≤ (center i:ℝ)+N by linarith)⟩

end
end FiniteRange.Games
