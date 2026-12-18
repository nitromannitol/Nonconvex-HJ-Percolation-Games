import FiniteRange.Games.Assembly.DiscreteRingGeometry
import FiniteRange.Games.Assembly.Trials
import FiniteRange.Games.Assembly.OrderedNet

/-! H8. The enlarged tests read only the annular site vectors. For
each center, separate the next support from all earlier supports. -/
open MeasureTheory Filter Set Real
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def ringBad (P : Finset (X →+ ℝ)) (u j R : ℝ) (a : X) : Set Ω :=
  {ω | ∃ p ∈ P, ∃ k : ℕ, R/j ≤ k ∧ ∃ x, R/(2*j) ≤ dist x a ∧ dist x a ≤ 2*R ∧
    m.D*k ≤ dist x a/4 ∧ u < m.mean p k x ω}

def RingSuccess (P : Finset (X →+ ℝ)) (u j R : ℝ) (y : X) (ω : Ω) : Prop :=
  ∀ p ∈ P, ∀ k : ℕ, R/j ≤ k → ∀ x, R/j ≤ dist x y → dist x y ≤ R →
    m.D*k ≤ dist x y/8 → m.mean p k x ω ≤ u

omit [IsProbabilityMeasure μ] in
theorem ring_round (P : Finset (X →+ ℝ)) (u : ℝ) {j R : ℝ} (hj : 2 ≤ j) (hR : 0 < R)
    {a y : X} (ha : dist y a ≤ R/(4*j))
    {ω : Ω} (h : ω ∉ m.ringBad P u j R a) : m.RingSuccess P u j R y ω := by
  intro p hp k hk x hx hx' hD
  obtain ⟨h₁,h₂,h₃⟩ := ring_rounding hR hj ha hx hx' hD
  exact le_of_not_gt fun hh => h ⟨p,hp,k,hk,x,h₁,h₂,h₃,hh⟩

omit [IsProbabilityMeasure μ] in
theorem ring_local (P : Finset (X →+ ℝ)) (u : ℝ) {j R : ℝ} (hj : 2 ≤ j) (hR : 0 < R)
    (a : X) : MeasurableSet[restrictionSigma m.g {z | R/(4*j) ≤ dist z a ∧ dist z a ≤ 3*R}]
      (m.ringBad P u j R a) := by
  let S := {z | R/(4*j) ≤ dist z a ∧ dist z a ≤ 3*R}
  let V := fun k : ℕ => {x | R/(2*j) ≤ dist x a ∧ dist x a ≤ 2*R ∧ m.D*k ≤ dist x a/4}
  have hv (k : ℕ) : (V k).Finite := (m.finite a (2*R)).subset fun _ hx => hx.2.1
  have hh (p : X →+ ℝ) (k : ℕ) (x : X) (hx : x ∈ V k) :
      MeasurableSet[restrictionSigma m.g S] {ω | u < m.mean p k x ω} :=
    m.mean_restrict p k x S (fun _ hz => ring_support hR hj hx.1 hx.2.1 hx.2.2 hz)
      measurableSet_Ioi
  have hu := P.finite_toSet.measurableSet_biUnion
    (f := fun p => ⋃ k ∈ {k : ℕ | R/j ≤ k}, ⋃ x ∈ V k, {ω | u < m.mean p k x ω})
    (fun p _ => MeasurableSet.biUnion (Set.to_countable _)
      fun k _ => (hv k).measurableSet_biUnion (fun x hx => hh p k x hx))
  convert hu using 1
  ext ω
  simp only [ringBad,V,Set.mem_setOf_eq,Set.mem_iUnion,Finset.mem_coe,exists_prop,and_assoc]

theorem ring_cost_at (P : Finset (X →+ ℝ)) (u : ℝ) {j N L p : ℝ}
    (hj : 2 ≤ j) (hN : 0 < N) (hL : 0 ≤ L) (hρ : m.ρ < N*exp (-L)) (hp : 0 ≤ p)
    (a : X) (hpr : ∀ R ∈ Icc (N*exp (-L)) (N*exp (-L/2)), μ.real (m.ringBad P u j R a) ≤ p) :
    ∃ K : ℕ, L/(2*log (16*j)) < K ∧
      μ.real {ω | ∀ R ∈ Icc (N*exp (-L)) (N*exp (-L/2)), ω ∈ m.ringBad P u j R a} ≤ p^K := by
  obtain ⟨K,r,hK,hr,hs,hpos⟩ := ring_radii N L j hN hL hj
  have hmono : Monotone r := monotone_nat_of_le_succ fun i => by
    rw [hs]
    exact le_mul_of_one_le_left (hpos i).le (by linarith only [hj])
  refine ⟨K,hK,le_trans (measureReal_mono (s₂ :=
    {ω | ∀ i < K, ω ∈ m.ringBad P u j (r i) a})
    (fun _ hh i hi => hh _ (hr i hi))) ?_⟩
  refine m.trials _ (fun i => {z | r i/(4*j) ≤ dist z a ∧ dist z a ≤ 3*r i})
    hp hρ (fun i _ => m.ring_local P u hj (hpos i) a) (fun i hi => hpr _ (hr i hi)) ?_
  intro i k hik hk x hx y hy
  have hratio := hmono (show i+1 ≤ k from hik)
  rw [hs] at hratio
  exact (hr i (hik.trans hk)).1.trans (ring_separation (hpos i) hj hratio hx.2 hy.1)

end
end FiniteRange.Games.TranslateModel
