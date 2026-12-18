import FiniteRange.Games.Assembly.LatticeModel
import FiniteRange.Games.Assembly.HighRankLimit
import FiniteRange.Games.Assembly.ExponentialRate
import FiniteRange.Games.MoveCover

/-! Ordered comparisons on ambient lattice boxes give the exceptional
probability condition at every translate, with no dependence on how
the lattice sits in the ambient Euclidean space. -/
open MeasureTheory Filter Real
namespace FiniteRange.Games
open TranslateModel
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (q : I → J → Site d)
open scoped LatticeDistance

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {g : Ω → PayoffField (Site d) I J} {M D : ℝ}
  (hg : StandingHypotheses μ g M) (hD : 1 ≤ D) (hb : ∀ i j, ‖embed (q i j)‖ ≤ D)
  (rule : Rule) (origin : Site d)

def OrderedBoxes (μ : Measure Ω) (g : Ω → PayoffField (Site d) I J) (rule : Rule) :=
  ∀ S : ℝ, 0 ≤ S → ∀ R A : ℕ, 0 < A → ∀ ε : ℝ, 0 < ε →
    ∃ B C c : ℝ, 0 ≤ B ∧ 0 < C ∧ 0 < c ∧ ∀ N : ℕ, 0 < N → ∃ E : Set Ω,
      μ.real E ≤ C*exp (-c*N) ∧ ∀ ω∉E, ∀ p : Space d, ‖p‖≤S →
      ∀ n : ℕ, 0<n → (N:ℝ)≤A*n → ∀ x y : Site d,
      dist (embed x) 0≤R*N → dist (embed y) 0≤R*N →
      ∀ z : moveGroup q, z.val = y-x →
      z ∈ positiveSteps (moveGroupPosition q) (realMoveBasis q) →
      (sampleGame q g ω p).average rule n x - (sampleGame q g ω p).average rule n y ≤
        ε+B*dist (embed x) (embed y)/n

theorem lattice_spatial (ho : OrderedBoxes q μ g rule) (i : ℕ) :
    (onTranslate q hg hD hb rule origin).AllSpatial (moveGroupPosition q)
      (realMoveBasis q) (TailKind.strong i).horizons := by
  intro p A hA ε he
  have ha := zero_lt_one.trans hA
  obtain ⟨R,hR⟩ := exists_nat_gt (‖embed origin‖+A)
  obtain ⟨K,hK⟩ := exists_nat_gt A
  have hk : 0 < K := by exact_mod_cast ha.trans hK
  obtain ⟨B,C,c,hB,hC,hc,h⟩ := ho ‖p.val‖ (norm_nonneg _) R K hk ε he
  refine ⟨B,hB,exponential_strong i hC hc ?_⟩
  filter_upwards [eventually_gt_atTop 0] with N hN
  obtain ⟨E,hE,hgood⟩ := h N hN
  refine le_trans (measureReal_mono ?_) hE
  rintro ω ⟨x,hx,y,hy,n,hxy,hn,_,hbad⟩
  by_contra hw
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : 0 < n := by exact_mod_cast (div_pos (by positivity : 0 < (N:ℝ)) ha).trans_le hn
  have hb' (z : moveGroup q) (hz : dist z 0 ≤ A*N) :
      dist (embed (origin+z.val)) 0 ≤ R*N := by
    rw [moveGroup_ambient_dist,AddSubgroup.coe_zero,embed_zero,dist_zero_right] at hz
    rw [embed_add,dist_zero_right]
    refine (norm_add_le _ _).trans ?_
    have hh := mul_le_mul_of_nonneg_right hR.le (Nat.cast_nonneg (α:=ℝ) N)
    linarith only [hz,hh,le_mul_of_one_le_right (norm_nonneg (embed origin)) hN']
  have hh := hgood ω hw p.val le_rfl n hn'
    (by linarith only [(div_le_iff₀ ha).mp hn, mul_le_mul_of_nonneg_right hK.le (Nat.cast_nonneg (α:=ℝ) n)])
    _ _ (hb' x hx) (hb' y hy) (y-x) (by simp) hxy
  simp only [add_zero,onTranslate_mean,moveGroup_ambient_dist] at hbad
  rw [embed_add,embed_add,dist_add_left] at hh
  linarith only [hh,hbad]

end
end FiniteRange.Games
