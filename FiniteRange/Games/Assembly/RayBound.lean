import FiniteRange.Games.Assembly.RayGeometry
import FiniteRange.Games.Assembly.RayTrials
import FiniteRange.Games.Assembly.ContactDecay
import FiniteRange.Games.RayObservation

/-! H4. The test at the short horizon is the only exceptional event.
No restriction to this test is used when taking independent products. -/
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace FiniteRange.Games.TranslateModel
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def shortFailure (pos : X →+ E) (Q : Set E) (h : ℕ) (R c : ℝ) :=
  {ω | ∃ x, dist x 0 ≤ R ∧ ∃ ξ ∈ Q, c < m.mean (projectedPotential pos ξ) h x ω}

theorem ray_initial_bound (pos : X →+ E) (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    (p e : E) (he : ‖e‖ = 1) {K T h : ℕ} (hK : 1 ≤ K) (hT : m.ρ < T) (hh : 0 < h)
    {b δ g c a β π₀ w : ℝ} (hb : 0 < b) (hb' : b < 1)
    (hδ : 0 < δ) (hδ' : δ < 1/4) (hw : 0 < w) (hw' : w ≤ 1)
    (hc : a-g/4 < c) (hg : 0 < g) (hstep : (h:ℝ) ≤ δ*T)
    (hgap : b*m.D^2*(h:ℝ)^2/(2*δ*T) < β*h)
    (hcost : δ*(m.D^2+2*(4*m.D*K)*(4*(4*m.D*K)+1)) ≤ (w/4)^2)
    (hloss : b*δ*(4*(4*m.D*K)+3*m.D+1) ≤ g/2)
    (hlow : μ.real (m.hit (projectedPotential pos p) T (w*T) (Ici (a-g)) 0) ≤ 1-π₀) :
    m.contactProb (projectedPotential pos p) (projectedPotential pos (p+(b*δ) • e))
      (b*δ) c (5*K*T) 0 ≤
    μ.real (m.shortFailure pos (Metric.closedBall (p+b • e) (b-b*δ)) h
      (2*(5*m.D*K*T)) (c-β)) + rayCost m.D w d * (K:ℝ)^d * (1-π₀)^K := by
  have ht := m.range_nonneg.trans_lt hT
  have ht' : 0 < T := by exact_mod_cast ht
  have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
  have hd := m.pos
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hdt : m.D*T ≤ m.D*K*T := by linarith only [mul_le_mul_of_nonneg_left hk (mul_pos hd ht).le]
  have hiso : Isometry pos := Isometry.of_dist_eq fun x y => by rw [dist_eq_norm,← hdist]
  refine m.ray_trials hiso he _ hK hT hw hw' hlow _ _ ?_
  intro ω hω hgood
  have heq : m.D*(contactAge (5*K*T) 0:ℝ) = 5*m.D*K*T := by
    rw [contactAge]
    push_cast
    ring
  have hv : aperture (b*δ) 0 = 2*b*δ := by unfold aperture; norm_num; ring
  unfold contact at hω
  rw [heq,hv] at hω
  obtain ⟨y,hy,W,hW⟩ := hω
  refine ⟨y,hy,fun i hi => ?_⟩
  let L := rayLength m.D T i
  have hL : 0 < L := by unfold L rayLength; positivity
  have hmax : L ≤ 4*m.D*K*T := by
    have hi' : (i:ℝ)+1 ≤ K := by exact_mod_cast hi
    unfold L rayLength
    linarith only [mul_le_mul_of_nonneg_right hi' (mul_pos hd ht).le]
  have hLR : L+m.D*T ≤ 5*m.D*K*T := by linarith only [hmax,hdt]
  have hcut : b*δ*(L+T) < 5*m.D*K*T := by
    have h₁ : b*δ < 1 := (mul_lt_of_lt_one_left hδ hb').trans (by linarith only [hδ'])
    linarith only [hLR,mul_lt_mul_of_pos_right h₁ (add_pos hL ht),mul_le_mul_of_nonneg_right m.one_le ht.le]
  have hhT : h ≤ T := by exact_mod_cast (hstep.trans (mul_le_of_le_one_left ht.le (by linarith only [hδ']) : δ*T ≤ (T:ℝ)))
  have hs (x : X) (hx : dist x y ≤ L) (ξ : E) (hξ : ‖ξ-(p+b • e)‖ ≤ b-b*δ) :
      ((m.game ω).tilt (projectedPotential pos ξ)).total m.rule h x ≤ (c-β)*h := by
    apply (div_le_iff₀ hh').mp
    apply le_of_not_gt
    intro hhx
    exact hgood ⟨x,by linarith only [hx,hy,hLR,mul_pos hd ht,dist_triangle x y 0],ξ,by rwa [Metric.mem_closedBall,dist_eq_norm],hhx⟩
  obtain ⟨x,hn,hf,ha,hb₁⟩ := projected_ray_contact_observation pos hdist m.finite
    (m.game ω) m.rule hd m.jump hb hδ (by linarith only [hδ']) ht' hh hhT he hL hLR hcut hgap hW hs
  refine ⟨x,?_,?_⟩
  · rw [hdist] at hf hn ha
    rw [map_sub] at ha
    rw [dist_eq_norm,← sub_sub]
    exact ray_alignment_bound he hd hw ht hh' hδ (by linarith only [hδ']) hstep hL hf hn hmax ha hcost
  · apply (le_div_iff₀ ht).mpr
    have h₁ := mul_le_mul_of_nonneg_left (hf.trans hmax) (mul_pos hb hδ).le
    linarith only [hb₁,h₁,mul_le_mul_of_nonneg_right hloss ht.le,mul_lt_mul_of_pos_right hc ht,mul_pos hg ht]

end
end FiniteRange.Games.TranslateModel
