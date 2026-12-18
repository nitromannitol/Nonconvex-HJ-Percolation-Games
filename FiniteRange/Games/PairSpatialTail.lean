import FiniteRange.Games.PairProbability
import FiniteRange.Games.ProportionalTail
import FiniteRange.Games.Tilt

/-! S4: the all-word good event can be imposed simultaneously at all
starts in a proportional lattice ball. At a fixed tolerance the
additive error allowance may be a fixed small multiple of N, giving
an exponential bound that in particular implies every strong class. -/

open MeasureTheory Filter

namespace FiniteRange.Games

noncomputable section

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}

theorem pairBad_proportional_ball (g : Ω → PayoffField (Site d) I J)
    (f : SiteVector I J → ℝ) (mean : ℝ) (e v : Site d) (η P : ℝ) (D : ℕ)
    {c C b : ℝ} (hc : 0<c) (hC : 0<C) (hb : 0<b)
    (htail : ∀ x : Site d, ∀ a≥0, μ.real (pairBad g f mean e v η P a x)≤C*Real.exp (-c*a)) :
    ∃ K : ℝ, 0<K∧∀ N : ℕ, 0<N →
      μ.real {ω | ∃ x : Site d, dist (embed x) 0≤D*N ∧
        ω∈pairBad g f mean e v η P (b*N) x}≤K*Real.exp (-c*b*N/2) := by
  classical
  obtain ⟨K,hK,habs⟩ := polynomial_exp_absorb d (mul_pos hc hb) D
  refine ⟨C*K,mul_pos hC hK,?_⟩
  intro N hN
  let S := (latticeBall_finite (0:Site d) (D*N)).toFinset
  let E (x : ↥S) := pairBad g f mean e v η P (b*N) x
  have hsub : {ω | ∃ x : Site d, dist (embed x) 0≤D*N∧ω∈pairBad g f mean e v η P (b*N) x}⊆⋃ x : ↥S,E x := by
    rintro ω ⟨x,hx,hω⟩
    exact Set.mem_iUnion.mpr ⟨⟨x,(latticeBall_finite (0:Site d) (D*N)).mem_toFinset.mpr (by simpa [embed_zero] using hx)⟩,hω⟩
  have hcard : (S.card:ℝ)≤((2*D*N+1:ℕ):ℝ)^d := by
    have h := latticeBall_card_bound (0:Site d) D N
    change S.card≤_ at h
    exact_mod_cast h
  calc
    _ ≤ μ.real (⋃ x : ↥S,E x) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ x : ↥S, μ.real (E x) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _x : ↥S, C*Real.exp (-c*(b*N)) := Finset.sum_le_sum (fun x _ => htail x _ (by positivity))
    _ = (S.card:ℝ)*C*Real.exp (-c*(b*N)) := by simp; ring
    _ ≤ C*((2*D*N+1:ℕ):ℝ)^d*Real.exp (-(c*b)*N) := by
      rw [show -(c*b)*(N:ℝ)= -c*(b*N) by ring]
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hC.le) (Real.exp_pos (-c*(b*N))).le
      exact h.trans_eq (by ring)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (habs N hN) hC.le
      simpa only [mul_assoc,neg_mul] using h

theorem pair_spatial_tail (q : I → J → Site d)
    (g : Ω → PayoffField (Site d) I J) (hg : Measurable g) (hs : Stationary μ g)
    (hd : FiniteRangeDependence (fun x y => dist (embed x) (embed y)) μ g)
    (f : SiteVector I J → ℝ) (hf : Measurable f) (rule : Rule)
    (e v : Site d) (hv : v≠0) {M : ℝ} (hM : 0≤M)
    (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M) (hb : ∀ᵐ ω ∂μ, ∀ x, |f (g ω x)|≤M)
    (hpair : ∀ᵐ ω ∂μ, (latticeGame q (g ω)).PairBounds rule e v (fun x => f (g ω x)) M)
    (D : ℕ) {S B : ℝ} (hS : 0≤S) (hBe : M+S*‖embed e‖≤B)
    (hBq : ∀ i j, M+S*‖embed (q i j)‖≤B) {η b : ℝ} (hη : 0<η) (hb' : 0<b) :
    ∃ P C c : ℝ, 0≤P∧0<C∧0<c∧∀ N : ℕ, 0<N → ∃ E : Set Ω,
      μ.real E≤C*Real.exp (-c*N) ∧
      ∀ ω∉E, ∀ p : Space d, ‖p‖≤S → ∀ n m : ℕ, ∀ x : Site d,
        dist (embed x) 0≤D*N → dist (embed (x+m • e)) 0≤D*N →
        (sampleGame q g ω p).total rule n x-(sampleGame q g ω p).total rule n (x+m • e)≤
          2*η*n+(2*P+2*B)*m+2*b*N := by
  obtain ⟨P,C,c,hP,hC,hc,ht⟩ := pairBad_tail g hg hs hd f hf hM hb e v hv hη
  let mean := ∫ ω, f (g ω 0) ∂μ
  obtain ⟨K,hK,hball⟩ := pairBad_proportional_ball g f mean e v η P D hc hC hb' ht
  refine ⟨P,K,c*b/2,hP,hK,by positivity,?_⟩
  intro N hN
  let E₁ := {ω | ∃ x : Site d, dist (embed x) 0≤D*N∧ω∈pairBad g f mean e v η P (b*N) x}
  let E₂ := {ω | ¬((∀ x i j, |g ω x i j|≤M)∧(latticeGame q (g ω)).PairBounds rule e v (fun x => f (g ω x)) M)}
  have hE₂ : μ E₂=0 := by
    exact ae_iff.mp (hpay.and hpair)
  refine ⟨E₁∪E₂,?_,?_⟩
  · have h := measureReal_union_le (μ := μ) E₁ E₂
    rw [show μ.real E₂=0 by simp [measureReal_def,hE₂],add_zero] at h
    apply h.trans
    have h' : μ.real E₁≤K*Real.exp (-c*b*N/2) := hball N hN
    rw [show -(c*b/2)*(N:ℝ)= -c*b*N/2 by ring]
    exact h' 
  · intro ω hω p hp n m x hx hy
    have hgood : (∀ x i j, |g ω x i j|≤M)∧(latticeGame q (g ω)).PairBounds rule e v (fun x => f (g ω x)) M := by
      by_contra h
      exact hω (Or.inr h)
    have he : M+|linearPotential p e|≤B := (add_le_add_right
      ((linearPotential_bound p e).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))) M).trans hBe
    have hq (i : I) (j : J) : M+|linearPotential p (q i j)|≤B := (add_le_add_right
      ((linearPotential_bound p (q i j)).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))) M).trans (hBq i j)
    have h := pairGood_ordered_comparison q g f mean rule e v hM ω hgood.1 hgood.2 p he hq n m x
      hη.le hP (fun hh => hω (Or.inl ⟨x,hx,hh⟩)) (fun hh => hω (Or.inl ⟨x+m • e,hy,hh⟩))
    linarith

end
end FiniteRange.Games
