import FiniteRange.Games.GeneralCone

/-! S5: the finite collection of directional alternatives supplies a
uniform exponential deviation bound from a deterministic center at
large tilt with bounded pure symbol. The zero-symbol case is allowed. -/

open MeasureTheory

namespace FiniteRange.Games

noncomputable section

variable {Ω I J K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype K] [Nonempty K] {d : ℕ}

theorem general_direction_escape_tail (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    {M : ℝ} (hs : StandingHypotheses μ g M) (rule : Rule) (e v : K → Site d)
    (f : K → SiteVector I J → ℝ) (hf : ∀ k, Measurable (f k))
    (hA : ∀ k, ∀ᵐ ω ∂μ, ∀ x, |f k (g ω x)|≤M)
    (hgen : ∀ z∈moveGroup q, ∃ n : K→ℕ, z=∑ k, n k • e k)
    (hdir : ∀ k, (∃ C, (latticeGame q (fun _ _ _ => 0)).ForcesMinVisit rule 0 (e k) C) ∨
      (∃ C, (latticeGame q (fun _ _ _ => 0)).ForcesMaxVisit rule 0 (-e k) C) ∨
      AvailablePair q g rule (e k) (v k) (f k) M μ)
    (A : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ R C c : ℝ, 0<R∧0<C∧0<c∧∀ p : Space d, p∈moveSpan q → R≤‖p‖ → |symbol q rule p|≤A →
      ∃ h : ℝ, ∀ n : ℕ, 0<n → ∀ x : Site d,
      μ.real {ω | ε< |(sampleGame q g ω p).average rule n x-h|}≤C*Real.exp (-c*n) := by
  classical
  have hh (k : K) : ∃ P C c : ℝ, 0≤P ∧ 0<C ∧ 0<c ∧
      (AvailablePair q g rule (e k) (v k) (f k) M μ →
      ∀ p : Space d, M+P+|∫ ω, f k (g ω 0) ∂μ|+|linearPotential p (v k)|≤linearPotential p (e k) →
      ∀ x : Site d, ∀ n : ℕ, ∀ b≥0,
        μ.real {ω | ε/2*n+b < |(sampleGame q g ω p).total rule n x-
          ((∫ ω', f k (g ω' 0) ∂μ)-linearPotential p (v k))*n|}≤C*Real.exp (-c*b)) := by
    by_cases ha : AvailablePair q g rule (e k) (v k) (f k) M μ
    · obtain ⟨P,C,c,hP,hC,hc,ht⟩ := cone_escape_tail q g hs.measurable hs.stationary hs.finiteRange rule
        (e k) (v k) ha.1 (f k) (hf k) hs.bound_nonneg (hA k) ha.2 (η := ε/2) (by positivity)
      exact ⟨P,C,c,hP,hC,hc,fun _ => ht⟩
    · exact ⟨0,1,1,le_rfl,one_pos,one_pos,fun hc => (ha hc).elim⟩
  choose P C c hP hC hc htail using hh
  let L := finiteMax (fun k => M+P k+|∫ ω, f k (g ω 0) ∂μ|)+1
  have hL : 0<L := by
    have h := le_finiteMax (fun k => M+P k+|∫ ω, f k (g ω 0) ∂μ|) (Classical.choice (inferInstance : Nonempty K))
    dsimp [L]
    linarith [hs.bound_nonneg,hP (Classical.choice (inferInstance : Nonempty K)),abs_nonneg (∫ ω, f (Classical.choice (inferInstance : Nonempty K)) (g ω 0) ∂μ)]
  let C' := finiteMax C
  let c' := finiteMin c*(ε/2)
  have hC' : 0<C' := hC (argmax C)
  have hc' : 0<c' := mul_pos (hc (argmin c)) (by positivity)
  obtain ⟨R,hR,hcover⟩ := general_direction_cone_cover q g rule e v f hs.bound_nonneg hs.bounded hA hgen hdir A hL
  refine ⟨R,C',c',hR,hC',hc',?_⟩
  intro p hp hnorm hsymbol
  obtain ⟨k,hk,hkl⟩ := hcover p hp hnorm hsymbol
  let h := (∫ ω, f k (g ω 0) ∂μ)-linearPotential p (v k)
  have hloss : M+P k+|∫ ω, f k (g ω 0) ∂μ|+|linearPotential p (v k)|≤linearPotential p (e k) := by
    have hh := le_finiteMax (fun k => M+P k+|∫ ω, f k (g ω 0) ∂μ|) k
    dsimp [L] at hkl
    linarith only [hh,hkl]
  refine ⟨h,?_⟩
  intro n hn x
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have he : {ω | ε< |(sampleGame q g ω p).average rule n x-h|}=
      {ω | ε/2*n+ε/2*n< |(sampleGame q g ω p).total rule n x-h*n|} := by
    ext ω
    simp only [Set.mem_setOf_eq,Game.average]
    rw [show (sampleGame q g ω p).total rule n x/n-h=
      ((sampleGame q g ω p).total rule n x-h*n)/n by field_simp,
      abs_div,abs_of_pos hn',lt_div_iff₀ hn']
    rw [show ε*(n:ℝ)=ε/2*n+ε/2*n by ring]
  rw [he]
  have ht := htail k hk p hloss x n (ε/2*n) (by positivity)
  apply ht.trans
  apply mul_le_mul (le_finiteMax C k) _ (Real.exp_pos _).le hC'.le
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_right (finiteMin_le c k) (show 0≤ε/2*n by positivity)
  dsimp [c']
  nlinarith

end
end FiniteRange.Games
