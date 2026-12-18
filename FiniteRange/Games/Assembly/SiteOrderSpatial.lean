import FiniteRange.Games.Assembly.SiteOrder
import FiniteRange.Games.Assembly.PairSequence
import FiniteRange.Games.PairSpatialTail
import FiniteRange.Games.Criteria

/-! S4. A site-dependent fresh-order probability changes neither the
separate-sign symbol nor the all-word comparison event. The latter
uses only the shared site payment in the two traces. -/
open MeasureTheory
namespace FiniteRange.Games
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}

omit [MeasurableSpace Ω] in
theorem separated_site_ordered_comparison (u v : Site d)
    (g : Ω→PayoffField (Site d) Bool Bool) (r : Ω→Site d→ℝ)
    (mean : ℝ) {M B η P b : ℝ} (ω : Ω)
    (_hM : 0≤M) (hp : ∀ x i j, |g ω x i j|≤M) (hr : ∀ x, 0≤r ω x)
    (hr' : ∀ x, r ω x≤1) (i j : Bool) (p : Space d)
    (hB : ∀ i j, M+|linearPotential p (separatedMoves u v i j)|≤B)
    (n m : ℕ) (x : Site d) (hη : 0≤η) (hP : 0≤P)
    (hx : ω∉pairBad g (fun a => a (!i) j) mean
      (separatedMoves u v i j) (separatedMoves u v (!i) j) η P b x)
    (hy : ω∉pairBad g (fun a => a (!i) j) mean
      (separatedMoves u v i j) (separatedMoves u v (!i) j) η P b
      (x+m • separatedMoves u v i j)) :
    (sampleGame (separatedMoves u v) g ω p).siteTotal (r ω) n x-
      (sampleGame (separatedMoves u v) g ω p).siteTotal (r ω) n
        (x+m • separatedMoves u v i j)≤2*η*n+(2*P+2*B)*m+2*b := by
  let q := separatedMoves u v
  let f := fun x i j => g ω x i j-linearPotential p (q i j)
  let G := latticeGame q f
  let W := G.siteTotal (r ω)
  have hpay (x : Site d) (i j : Bool) : |f x i j|≤B := by
    exact (abs_sub _ _).trans ((add_le_add_left (hp x i j) _).trans (hB i j))
  have hB₀ : 0≤B := (abs_nonneg _).trans (hpay x i j)
  have he : sampleGame q g ω p=G := rfl
  change (sampleGame q g ω p).siteTotal (r ω) n x-
    (sampleGame q g ω p).siteTotal (r ω) n (x+m • q i j)≤_
  rw [he]
  apply sequence_pair_comparison_of_word_bounds W (q i j) (q (!i) j)
    (fun x => f x (!i) j) (mean-linearPotential p (q (!i) j)) B hB₀
    (fun _ => rfl) (G.siteTotal_age (r ω) hr hr' hB₀ hpay)
    (fun n y => separated_site_pair_bounds u v f (r ω) hr hr' hpay i j (W n) y)
    n m x hη hP
  · intro w
    have hread : (fun x => f x (!i) j-(mean-linearPotential p (q (!i) j)))=
        (fun x => g ω x (!i) j-mean) := by funext x; dsimp [f]; ring
    rw [hread]
    exact le_of_not_gt (fun hh => hx ⟨true,w,hh⟩)
  · intro w
    have hread : (fun x => f x (!i) j-(mean-linearPotential p (q (!i) j)))=
        (fun x => g ω x (!i) j-mean) := by funext x; dsimp [f]; ring
    rw [hread]
    exact le_of_not_gt (fun hh => hy ⟨false,w,hh⟩)

theorem separated_site_directional_spatial (u v : Site d)
    (hmove : ∀ i j, separatedMoves u v i j≠0)
    (g : Ω→PayoffField (Site d) Bool Bool) (r : Ω→Site d→ℝ)
    {M : ℝ} (hs : StandingHypotheses μ g M)
    (hr : ∀ᵐ ω ∂μ, ∀ x, 0≤r ω x ∧ r ω x≤1)
    {S L : ℝ} (hS : 0≤S) (hL : 0≤L)
    (hm : ∀ i j, ‖embed (separatedMoves u v i j)‖≤L)
    (i j : Bool) (η b : ℝ) (hη : 0<η) (hb : 0<b) (D : ℕ) :
    ∃ B C c : ℝ, 0≤B ∧ 0<C ∧ 0<c ∧ ∀ N : ℕ, 0<N → ∃ E : Set Ω,
      μ.real E≤C*Real.exp (-c*N) ∧ ∀ ω∉E, ∀ p : Space d, ‖p‖≤S →
      ∀ n m : ℕ, ∀ x : Site d,
        dist (embed x) 0≤D*N →
        dist (embed (x+m • separatedMoves u v i j)) 0≤D*N →
        (sampleGame (separatedMoves u v) g ω p).siteTotal (r ω) n x-
          (sampleGame (separatedMoves u v) g ω p).siteTotal (r ω) n
            (x+m • separatedMoves u v i j)≤η*n+B*m+b*N := by
  let f := fun a : SiteVector Bool Bool => a (!i) j
  have hf : Measurable f := (measurable_pi_apply j).comp (measurable_pi_apply (!i))
  let e := separatedMoves u v i j
  let v' := separatedMoves u v (!i) j
  obtain ⟨P,C,c,hP,hC,hc,ht⟩ := pairBad_tail g hs.measurable hs.stationary hs.finiteRange f hf
    hs.bound_nonneg (hs.bounded.mono fun ω hw x => hw x (!i) j) e v' (hmove (!i) j)
    (η:=η/2) (by positivity)
  let mean := ∫ ω, f (g ω 0) ∂μ
  obtain ⟨K,hK,hball⟩ := pairBad_proportional_ball g f mean e v' (η/2) P D hc hC
    (b:=b/2) (by positivity) ht
  let B := M+S*L
  have hB₀ : 0≤B := by dsimp [B]; exact add_nonneg hs.bound_nonneg (mul_nonneg hS hL)
  refine ⟨2*P+2*B,K,c*(b/2)/2,by positivity,hK,by positivity,fun N hN => ?_⟩
  let E₁ := {ω | ∃ x : Site d, dist (embed x) 0≤D*N ∧
    ω∈pairBad g f mean e v' (η/2) P ((b/2)*N) x}
  let E₂ := {ω | ¬((∀ x i j, |g ω x i j|≤M)∧∀ x, 0≤r ω x ∧ r ω x≤1)}
  have hE₂ : μ E₂=0 := ae_iff.mp (hs.bounded.and hr)
  refine ⟨E₁∪E₂,?_,?_⟩
  · have h := measureReal_union_le (μ:=μ) E₁ E₂
    rw [show μ.real E₂=0 by simp [measureReal_def,hE₂],add_zero] at h
    exact h.trans ((hball N hN).trans_eq (by congr 2; ring))
  · intro ω hω p hp n m x hx hy
    have hw : (∀ x i j, |g ω x i j|≤M)∧∀ x, 0≤r ω x∧r ω x≤1 := by
      by_contra h
      exact hω (Or.inr h)
    have hB (i j : Bool) : M+|linearPotential p (separatedMoves u v i j)|≤B := by
      have h := (linearPotential_bound p (separatedMoves u v i j)).trans
        (mul_le_mul hp (hm i j) (norm_nonneg _) hS)
      exact add_le_add_right h M
    have hh := separated_site_ordered_comparison u v g r mean ω hs.bound_nonneg hw.1
      (fun x => (hw.2 x).1) (fun x => (hw.2 x).2) i j p hB n m x
      (show 0≤η/2 by positivity) hP
      (fun hh => hω (Or.inl ⟨x,hx,hh⟩))
      (fun hh => hω (Or.inl ⟨x+m • e,hy,hh⟩))
    linarith

end
end FiniteRange.Games
