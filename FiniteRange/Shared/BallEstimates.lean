import FiniteRange.Shared.EvolutionData
import FiniteRange.HJ.ContactStationary

/-! Fix a slope radius and choose the speed after the evolved Lipschitz
constant is known. The same speed serves cone comparison and measurability. -/
open Set Metric MeasureTheory
namespace FiniteRange.HJ
open FiniteRange.Shared
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {d : ℕ} {S : Ω → Evolution d} {H : Ω → Hamiltonian d} {P M L A : ℝ}

structure BallEstimates (H : Ω → Hamiltonian d) (S : Ω → Evolution d) (P A L M : ℝ) : Prop where
  radius : 1 ≤ P
  speed : 1 ≤ M
  time : 0 ≤ A
  space : 0 ≤ L
  sp : ∀ ω g, SpatialLipschitz P g → ∀ t ≥ 0, SpatialLipschitz L (S ω t g)
  tm : ∀ ω g, SpatialLipschitz P g → ∀ x s t, 0 ≤ s → 0 ≤ t → |S ω s g x-S ω t g x| ≤ A*|s-t|
  lip : ∀ ω y p q, ‖p‖ ≤ max 1 L → ‖q‖ ≤ max 1 L → |H ω p y-H ω q y| ≤ M*‖p-q‖
  spatial : ∃ θ : Modulus, ∀ ω y z p, ‖p‖ ≤ max 1 L → |H ω p y-H ω p z| ≤ θ ‖y-z‖

omit [MeasurableSpace Ω] in
theorem EvolutionData.ball (h : EvolutionData H S) (hr : UniformRegularity H)
    (hP : 1 ≤ P) : ∃ A L M, BallEstimates H S P A L M := by
  obtain ⟨A,L,hA,hL,hb⟩ := h.estimates P hP
  obtain ⟨C,_,θ,hc,hm⟩ := hr _ (le_max_left 1 L)
  exact ⟨A,L,max 1 C,hP,le_max_left _ _,hA,hL,fun ω g hg => (hb ω g hg).1,
    fun ω g hg => (hb ω g hg).2,fun ω y p q hp hq => (hc ω y p q hp hq).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),θ,hm⟩

namespace BallEstimates

omit [MeasurableSpace Ω] in
theorem planes (h : BallEstimates H S P A L M) :
    ∀ ω p, ‖p‖ ≤ P → ∀ t ≥ 0, SpatialLipschitz L (S ω t (plane p)) :=
  fun ω p hp => h.sp ω _ (plane_lipschitz hp)

omit [MeasurableSpace Ω] in
theorem variation (h : BallEstimates H S P A L M) :
    ∀ ω t x y p, 0 < t → ‖p‖ ≤ P →
      |affineDecrease (S ω) t x p-affineDecrease (S ω) t y p| ≤ (P+L)*‖x-y‖/t := by
  intro ω t x y p ht hp
  unfold affineDecrease decrease
  rw [← sub_div,abs_div,abs_of_pos ht,show plane p x - S ω t (plane p) x -
    (plane p y - S ω t (plane p) y) = (plane p x-plane p y) -
    (S ω t (plane p) x-S ω t (plane p) y) by ring,add_mul]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add (plane_lipschitz hp x y) (h.planes ω p hp t ht.le x y))) ht.le

theorem order (h : BallEstimates H S P A L M) (X3 : ConeComparisonX3 d)
    (hH : ContinuousRandomField H) (hs : EvolutionData H S) (ω : Ω) :
    LocalOrder (S ω) P M := by
  obtain ⟨θ,hm⟩ := h.spatial
  exact localOrder_of_cauchy X3 (zero_le_one.trans h.radius) (zero_lt_one.trans_le h.speed)
    h.space (le_max_right _ _) (hH.2 ω) (h.lip ω) θ (hm ω) (hs.solves ω) (h.sp ω)

theorem planeLocal (h : BallEstimates H S P A L M) (X3 : ConeComparisonX3 d)
    (hH : ContinuousRandomField H) (hs : EvolutionData H S) : PlaneLocal S H P M := by
  obtain ⟨θ,hm⟩ := h.spatial
  intro p hp t ht x a
  exact measurable_affineDecrease_restriction X3 hH S (zero_le_one.trans h.radius)
    h.space (le_max_right _ _) (zero_lt_one.trans_le h.speed) h.lip θ hm hs.solves h.planes
    x p hp ht measurableSet_Ioi

theorem stationarity (h : BallEstimates H S P A L M) (X3 : ConeComparisonX3 d)
    (hH : ContinuousRandomField H) (hst : Stationary μ H) (hs : EvolutionData H S)
    (p : Space d) (hp : ‖p‖ ≤ P) (t : ℝ) (ht : 0 < t) (x : Space d) (B : Set ℝ)
    (hB : MeasurableSet B) :
    μ (affineField S p t x ⁻¹' B) = μ (affineField S p t 0 ⁻¹' B) := by
  obtain ⟨θ,hm⟩ := h.spatial
  exact affineDecrease_stationary X3 hH hst S (zero_le_one.trans h.radius)
    h.space (le_max_right _ _) (zero_lt_one.trans_le h.speed) h.lip θ hm hs.solves hs.add
    h.planes x p hp ht B hB

end BallEstimates
end FiniteRange.HJ
