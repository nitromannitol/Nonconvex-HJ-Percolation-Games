import FiniteRange.Games.Assembly.LineShift
import FiniteRange.Games.Assembly.LineSlopeLipschitz

/-! L8. On a single probability space retain the integer actions for
all coefficients, coordinate choices and role reversals. -/
open MeasureTheory Set
namespace FiniteRange.Games
noncomputable section
variable {Ω I J K L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure LineAction (μ : Measure Ω) where
  T : ℤ → Ω ≃ᵐ Ω
  pres : ∀ k, MeasurePreserving (T k) μ μ
  erg : ∀ k, k≠0 → Ergodic (T k) μ
  pos : ∀ k (n : ℕ), (T k)^[n] = ⇑(T ((n:ℤ)*k))
  neg : ∀ k (n : ℕ), (T k).symm^[n] = ⇑(T (-((n:ℤ)*k)))

namespace LineAction

def flip (a : LineAction μ) : LineAction μ where
  T k := a.T (-k)
  pres k := a.pres _
  erg k hk := a.erg _ (neg_ne_zero.mpr hk)
  pos k n := by rw [a.pos,mul_neg]
  neg k n := by rw [a.neg,mul_neg]

structure Field (a : LineAction μ) (g : Ω→PayoffField ℤ I J) (M : ℝ) : Prop where
  nonneg : 0≤M
  measurable : Measurable g
  bounded : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M
  cov : ∀ ω k x, g (a.T k ω) x = g ω (x+k)
  dep : FiniteRangeDependence dist μ g

variable {a : LineAction μ} {g : Ω→PayoffField ℤ I J} {M : ℝ}

theorem Field.stationary (h : a.Field g M) : Stationary μ g := by
  intro k
  have he : (fun ω x => g ω (x+k)) = g ∘ (a.T k) := by
    funext ω x
    exact (h.cov ω k x).symm
  rw [he,← Measure.map_map h.measurable (a.pres k).measurable,(a.pres k).map_eq]

theorem Field.transform (h : a.Field g M) (F : SiteVector I J → SiteVector K L)
    (hm : Measurable F) {B : ℝ} (hB : 0≤B)
    (hb : ∀ u, (∀ i j, |u i j|≤M) → ∀ i j, |F u i j|≤B) :
    a.Field (fun ω x => F (g ω x)) B where
  nonneg := hB
  measurable := measurable_pi_iff.mpr fun _ =>
    hm.comp ((measurable_pi_apply _).comp h.measurable)
  bounded := h.bounded.mono fun _ hw x => hb _ (hw x)
  cov := fun ω k x => congrArg F (h.cov ω k x)
  dep := h.dep.pullback id (fun _ _ => le_rfl) (fun _ => F) (fun _ => hm)

theorem Field.flip (h : a.Field g M) : a.flip.Field (fun ω x => g ω (-x)) M where
  nonneg := h.nonneg
  measurable := measurable_pi_iff.mpr fun _ => (measurable_pi_apply _).comp h.measurable
  bounded := h.bounded.mono fun _ hw _ => hw _
  cov := fun ω k x => by
    change g (a.T (-k) ω) (-x) = g ω (-(x+k))
    rw [h.cov,neg_add]
  dep := h.dep.pullback Neg.neg (fun _ _ => by rw [dist_neg_neg]) (fun _ => id)
    (fun _ => measurable_id)

theorem Field.dual (h : a.Field g M) :
    a.flip.Field (fun ω x j i => -g ω (-x) i j) M := by
  apply h.flip.transform (fun u j i => -u i j) _ h.nonneg
  · intro u hu i j
    simpa only [abs_neg] using hu j i
  · fun_prop

theorem Field.tilt (h : a.Field g M) (q : I→J→ℤ) {D : ℕ}
    (hm : ∀ i j, |(q i j:ℝ)|≤D) (p : ℝ) :
    a.Field (fun ω x i j => g ω x i j-p*(q i j:ℝ)) (M+D*|p|) := by
  have := h.nonneg
  apply h.transform (fun u i j => u i j-p*(q i j:ℝ)) _ (by positivity)
  · intro u hu i j
    exact (abs_sub _ _).trans (add_le_add (hu i j) (by
      rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_right (hm i j) (abs_nonneg _)))
  · fun_prop

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [IsProbabilityMeasure μ]

def canonical (g : Ω→PayoffField ℤ I J) (hg : Measurable g)
    (hs : Stationary μ g) (hd : FiniteRangeDependence dist μ g) : LineAction (μ.map g) where
  T := lineShift
  pres := lineShift_preserving g hg hs
  erg := lineShift_ergodic g hg hs hd
  pos := lineShift_iterate
  neg := lineShift_inv_iterate

theorem canonical_field (g : Ω→PayoffField ℤ I J) (hg : Measurable g)
    (hs : Stationary μ g) (hd : FiniteRangeDependence dist μ g) (hM : 0≤M)
    (hb : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M) :
    (canonical g hg hs hd).Field id M := by
  refine ⟨hM,measurable_id,?_,fun _ _ _ => rfl,hd.field_law hg⟩
  refine (ae_map_iff hg.aemeasurable ?_).mpr hb
  simp only [id_eq,setOf_forall]
  apply MeasurableSet.iInter; intro x
  apply MeasurableSet.iInter; intro i
  apply MeasurableSet.iInter; intro j
  exact measurableSet_le (by fun_prop) measurable_const

end LineAction
end
end FiniteRange.Games
