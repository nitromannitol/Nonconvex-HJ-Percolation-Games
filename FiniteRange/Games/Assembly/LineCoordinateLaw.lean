import FiniteRange.Games.Assembly.LineCoordinateTransfer
import FiniteRange.Games.Assembly.LineFieldLaw
import FiniteRange.Games.Assembly.LineExteriorLaw

/-! G1 rank one. Pull the actual stationary site vectors back along the
integer generator coordinate. Its spacing is at least one, so the
original Euclidean finite dependence range also bounds the new integer
range. -/
open MeasureTheory
namespace FiniteRange.Games
noncomputable section

variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem lineField_measurable (q : I→J→Site d) (e : ℤ ≃+ moveGroup q) (origin : Site d)
    (g : Ω→PayoffField (Site d) I J) (hg : Measurable g) :
    Measurable (lineField q e origin g) :=
  measurable_pi_iff.mpr (fun x => (measurable_pi_apply (origin+(e x).val)).comp hg)

theorem lineField_stationary (q : I→J→Site d) (e : ℤ ≃+ moveGroup q) (origin : Site d)
    (g : Ω→PayoffField (Site d) I J) (hg : Measurable g) (hs : Stationary μ g) :
    Stationary μ (lineField q e origin g) := by
  intro z
  let F : PayoffField (Site d) I J→PayoffField ℤ I J := fun f x => f (origin+(e x).val)
  have hF : Measurable F := lineField_measurable q e origin id measurable_id
  have hshift : Measurable (fun ω y => g ω (y+(e z).val)) :=
    measurable_pi_iff.mpr fun y => (measurable_pi_apply (y+(e z).val)).comp hg
  change Measure.map (fun ω x => g ω (origin+(e (x+z)).val)) μ=Measure.map (F∘g) μ
  have he : (fun ω x => g ω (origin+(e (x+z)).val))=F∘(fun ω y => g ω (y+(e z).val)) := by
    funext ω x
    dsimp [F,Function.comp_def]
    rw [map_add]
    change g ω (origin+((e x).val+(e z).val))=g ω (origin+(e x).val+(e z).val)
    rw [add_assoc]
  rw [he,← Measure.map_map hF hshift,← Measure.map_map hF hg,hs (e z).val]

theorem lineField_finiteRange (q : I→J→Site d) (e : ℤ ≃+ moveGroup q) (origin : Site d)
    (g : Ω→PayoffField (Site d) I J)
    (hd : FiniteRangeDependence (fun x y => dist (embed x) (embed y)) μ g) :
    FiniteRangeDependence dist μ (lineField q e origin g) := by
  apply hd.pullback (fun x => origin+(e x).val) _ (fun _ => id) (fun _ => measurable_id)
  intro x y
  rw [lineCoordinate_dist,line_distance]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (lineCoordinate_spacing q e) (abs_nonneg (((y-x:ℤ):ℝ)))

theorem lineField_bounded (q : I→J→Site d) (e : ℤ ≃+ moveGroup q) (origin : Site d)
    (g : Ω→PayoffField (Site d) I J) {M : ℝ} (hb : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M) :
    ∀ᵐ ω ∂μ, ∀ x i j, |lineField q e origin g ω x i j|≤M :=
  hb.mono fun _ hw _ _ _ => hw _ _ _

theorem lineMoves_length (q : I→J→Site d) (e : ℤ ≃+ moveGroup q) (i : I) (j : J) :
    ‖embed (q i j)‖=‖embed (e 1).val‖*|(lineMoves q e i j:ℝ)| := by
  have he := addEquiv_integer_embed q e (lineMoves q e i j)
  rw [lineCoordinate_move] at he
  rw [he,norm_smul,Real.norm_eq_abs,mul_comm]

theorem lineMoves_integer_bound (q : I→J→Site d) (e : ℤ ≃+ moveGroup q)
    {D : ℝ} (hD : 1≤D) (hb : ∀ i j, ‖embed (q i j)‖≤D) :
    ∃ D' : ℕ, 1≤D' ∧ ∀ i j, |(lineMoves q e i j:ℝ)|≤(D':ℝ) := by
  obtain ⟨D',hd⟩ := exists_nat_gt D
  refine ⟨D',by exact_mod_cast (show (1:ℝ)≤D' from hD.trans hd.le),fun i j => ?_⟩
  have hs := mul_le_mul_of_nonneg_right (lineCoordinate_spacing q e) (abs_nonneg (lineMoves q e i j:ℝ))
  rw [one_mul,← lineMoves_length] at hs
  exact hs.trans ((hb i j).trans hd.le)

end
end FiniteRange.Games
