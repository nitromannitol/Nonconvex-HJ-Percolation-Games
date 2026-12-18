import FiniteRange.Games.Assembly.RayHits
import FiniteRange.Games.Assembly.Net
import FiniteRange.Shared.Split
import Mathlib.Analysis.SpecificLimits.Normed

/-! H4. The ray test is imposed separately after estimating all separated
large-value events. The covering constant does not depend on the aperture. -/
open MeasureTheory Filter Set
namespace FiniteRange.Games
open FiniteRange.Shared
noncomputable section

def rayCost (D w : ℝ) (d : ℕ) := (40*D*((d:ℝ)+1)/w+1)^d

theorem ray_count (d : ℕ) (D w : ℝ) {π₀ ε : ℝ} (hp : 0 < π₀)
    (hp' : π₀ ≤ 1) (he : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ rayCost D w d * (K:ℝ)^d * (1-π₀)^K ≤ ε := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one d (sub_nonneg.mpr hp')
    (sub_lt_self 1 hp)).const_mul (rayCost D w d)
  rw [mul_zero] at h
  obtain ⟨K,hK,h'⟩ := ((eventually_ge_atTop 1).and (h.eventually (gt_mem_nhds he))).exists
  exact ⟨K,hK,by rw [mul_assoc]; exact h'.le⟩

def rayLength (D T : ℝ) (i : ℕ) := 4*((i:ℝ)+1)*D*T

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem ray_dist {D T w : ℝ} (hD : 1 ≤ D) (hT : 0 < T) (hw : w ≤ 1)
    (a : E) {e : E} (he : ‖e‖ = 1) {i j : ℕ} (hij : i < j) :
    T+2*(w*T/2+D*T) ≤ dist (a+rayLength D T i • e) (a+rayLength D T j • e) := by
  rw [dist_add_left,dist_comm,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,he,mul_one]
  apply le_trans _ (le_abs_self _)
  have hij' : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  unfold rayLength
  have h := mul_le_mul_of_nonneg_right hij' (mul_nonneg (zero_le_one.trans hD) hT.le)
  linarith [mul_le_mul_of_nonneg_right hD hT.le,mul_le_mul_of_nonneg_right hw hT.le]

namespace TranslateModel
variable {X I J Ω : Type*} [AddCommGroup X] [MetricSpace X] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} (m : TranslateModel X I J μ d)
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem ray_trials {ι : X → E} (hi : Isometry ι) {e : E} (he : ‖e‖ = 1)
    (p : X →+ ℝ) {K T : ℕ} (hK : 1 ≤ K) (hT : m.ρ < T)
    {w b π₀ : ℝ} (hw : 0 < w) (hw' : w ≤ 1)
    (hlow : μ.real (m.hit p T (w*T) (Ici b) 0) ≤ 1-π₀)
    (A bad : Set Ω)
    (hobs : ∀ ω ∈ A, ω ∉ bad → ∃ y : X, dist y 0 ≤ 5*m.D*K*T ∧
      ∀ i < K, ∃ x : X, dist (ι x) (ι y+rayLength m.D T i • e) ≤ w*T/4 ∧
        b ≤ m.mean p T x ω) :
    μ.real A ≤ μ.real bad + rayCost m.D w d * (K:ℝ)^d * (1-π₀)^K := by
  have ht := m.range_nonneg.trans_lt hT
  have hd := m.pos
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hπ := measureReal_nonneg.trans hlow
  obtain ⟨F,_,hc,hnet⟩ := lattice_net m.embed m.iso (0:X)
    (by positivity : 0 ≤ 5*m.D*K*T) (by positivity : 0 < w*T/4)
  have hF : (F.card:ℝ) ≤ rayCost m.D w d * (K:ℝ)^d := by
    unfold rayCost
    rw [← mul_pow]
    refine hc.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    field_simp
    nlinarith
  let z := fun a i => ι a+rayLength m.D T i • e
  let E₀ := fun a => {ω | ∀ i < K, ω ∈ m.spanHit ι p T (w*T/2) (Ici b) (z a i)}
  have hpr (a) : μ.real (E₀ a) ≤ (1-π₀)^K := by
    refine m.separated_hits hi _ _ _ measurableSet_Ici (z a) hT
      (fun _ _ hij _ => ray_dist m.one_le ht hw' _ he hij) ?_
    rwa [show 2*(w*(T:ℝ)/2)=w*T by ring]
  have h : μ.real (A ∩ badᶜ) ≤ F.card * (1-π₀)^K := by
    refine cover_probability (E := E₀) F ?_ (fun a _ => hpr a)
    rintro ω ⟨ha,hb⟩
    obtain ⟨y,hy,hs⟩ := hobs ω ha hb
    obtain ⟨a,ha,hya⟩ := hnet y hy
    refine ⟨a,ha,fun i hi' => ?_⟩
    obtain ⟨x,hx,hval⟩ := hs i hi'
    refine ⟨x,?_,hval⟩
    apply (dist_triangle _ (ι y+rayLength m.D T i • e) _).trans
    unfold z
    rw [dist_add_right,hi.dist_eq]
    linarith
  have hs : A ⊆ bad ∪ (A ∩ badᶜ) := by intro ω hω; by_cases h : ω ∈ bad <;> simp [h,hω]
  refine (measureReal_mono hs (measure_ne_top μ _)).trans ((measureReal_union_le _ _).trans ?_)
  exact add_le_add le_rfl (h.trans (mul_le_mul_of_nonneg_right hF (pow_nonneg hπ _)))

end TranslateModel
end
end FiniteRange.Games
