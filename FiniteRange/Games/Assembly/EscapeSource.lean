import FiniteRange.Games.Assembly.BoundaryTrial
import FiniteRange.Games.Assembly.EscapeContact
import FiniteRange.Games.Assembly.Escape

/-! H9. Obtain contact observations under escape and restrict low
slopes with large upper level to a deterministic bounded set. -/
open Filter MeasureTheory Real Set Topology
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (pos : X →+ E)

theorem escape_cap {r : TailKind} (hr : m.GapBound pos r)
    {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (p : E) {b c' : ℝ} (hbc : b < c') :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ q, m.Low pos b q → c' ≤ m.level pos r q → ‖q-p‖ ≤ A := by
  obtain ⟨R,hR⟩ := hr (max (M-c') (b+M)) (c'-b) (sub_pos.mpr hbc)
  refine ⟨max 1 (R+‖p‖),le_max_left _ _,?_⟩
  intro q hq hu
  obtain ⟨hl,_,_,_,hh⟩ := m.order pos r q h
  have hv := m.low_floor pos h hq r
  refine (norm_sub_le _ _).trans ((add_le_add_left (hR q ?_ ?_) _).trans (le_max_right _ _))
  · rw [abs_le]
    exact ⟨by linarith only [hh,hu,le_max_left (M-c') (b+M)],
      by linarith only [hl,hv,le_max_right (M-c') (b+M)]⟩
  · linarith only [hu,hv]

theorem escape_supply (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    {r : TailKind} {p : E} {K : Set X} (hs : m.Spatial (projectedPotential pos p) K r.horizons)
    {b c e : ℝ} (hbc : b < c) (hce : c < e) (he : e < m.level pos r p) (A : ℝ) :
    m.Supply pos p r b c A K False := by
  obtain ⟨f,hcf,hfe⟩ := exists_between hce
  let B := M+m.D*‖p‖
  have hB : 0 ≤ B := add_nonneg hM (mul_nonneg m.pos.le (norm_nonneg _))
  obtain ⟨α,hα,hh⟩ := m.escape_boundary_contact pos hdist p K hB hbc hcf hfe
  refine ⟨α,hα,?_⟩
  filter_upwards [hh,eventually_gt_atTop 0] with j hj hj' F hp
  obtain ⟨C,hC,hsp⟩ := m.spatial_slab hs hα (show 0 < 1/(2*j) by positivity)
  obtain ⟨L₀,hL⟩ := hj C hC
  refine ⟨C+(B+|c|)/m.D,add_nonneg hC (div_nonneg (by positivity) m.pos.le),False.elim,?_⟩
  filter_upwards [hsp,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with ν hv hν hu Q hQ
  let T := fun (N : ℕ) (ω : Ω) => Q N ω ∧ (∀ x i j, |m.g ω x i j| ≤ M) ∧
    ∀ R : ℝ, r.start ν N ≤ R → ∀ z x : X, dist z 0 ≤ exp (3*r.length ν N)*R →
      dist x z ≤ R → x-z ∈ K → ∀ t : ℕ, α*R ≤ t → (t:ℝ) ≤ R →
      m.mean (projectedPotential pos p) t z ω ≤ m.mean (projectedPotential pos p) t x ω +
        1/(2*j)+C*dist z x/t
  have hf := m.high_observation pos h he (P:=T) (hQ.and ((rate_ae r.horizons h).and hv))
  apply (hf.and_eventually (hL.and (((r.length_top hν).eventually
    (eventually_ge_atTop L₀)).and (r.length_le hu)))).mono
  rintro N ⟨⟨ω,⟨hq,hw,hsp'⟩,x,hx,hhigh⟩,hn,hl,hl'⟩
  refine ⟨ω,hq,?_⟩
  intro hring
  obtain ⟨y,R,z,W,hy,hR,hr,hz,hc,hm⟩ :=
    hn _ hl hl' ω x F hp hx (m.projected_payoff pos hdist p hw) hhigh hring hsp'
  exact ⟨⟨y,z,R,W,hy,hR,hr,hz,hc,hm⟩⟩

end
end FiniteRange.Games.TranslateModel
