import FiniteRange.Games.EscapeProbability
import FiniteRange.Games.SeparatedCone

/-! S5: collect the finite directional word estimates, then apply the
compact separated cone cover to obtain actual fixed-tolerance tail
bounds uniformly over all large slopes with bounded pure symbol. -/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace FiniteRange.Games

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}

theorem separated_escape_tail (u v : Site d)
    (hmove : ∀ i j, separatedMoves u v i j ≠ 0)
    (g : Ω → PayoffField (Site d) Bool Bool) (hg : Measurable g) (hs : Stationary μ g)
    (hd : FiniteRangeDependence (fun y z => dist (embed y) (embed z)) μ g)
    (rule : Rule) {M : ℝ} (hM : 0≤M)
    (hb : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M) (K : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ R C c : ℝ, 0<R∧0<C∧0<c∧
      ∀ p : Space d, p∈moveSpan (separatedMoves u v) → R≤‖p‖ →
        |symbol (separatedMoves u v) rule p|≤K →
      ∃ h : ℝ, ∀ n : ℕ, 0<n → ∀ x : Site d,
        μ.real {ω | ε< |(sampleGame (separatedMoves u v) g ω p).average rule n x-h|}≤
          C*Real.exp (-c*n) := by
  classical
  let e := fun a : Bool×Bool => separatedMoves u v a.1 a.2
  let w := fun a : Bool×Bool => separatedMoves u v (!a.1) a.2
  let f := fun (a : Bool×Bool) (pay : SiteVector Bool Bool) => pay (!a.1) a.2
  have hf (a : Bool×Bool) : Measurable (f a) := (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hp (a : Bool×Bool) : ∀ᵐ ω ∂μ, (latticeGame (separatedMoves u v) (g ω)).PairBounds rule
      (e a) (w a) (fun x => f a (g ω x)) M := by
    filter_upwards [hb] with ω hω
    intro x F
    exact separated_pair_bounds u v (g ω) rule hω a.1 a.2 F x
  have hh (a : Bool×Bool) := cone_escape_tail (separatedMoves u v) g hg hs hd rule
    (e a) (w a) (hmove (!a.1) a.2) (f a) (hf a) hM
    (hb.mono fun ω hω x => hω x (!a.1) a.2) (hp a) (η := ε/2) (by positivity)
  choose P C c hP hC hc htail using hh
  let L := finiteMax (fun a => M+P a+|∫ ω, f a (g ω 0) ∂μ|)
  let C' := finiteMax C
  let c' := finiteMin c*(ε/2)
  have hC' : 0<C' := hC (argmax C)
  have hc' : 0<c' := mul_pos (hc (argmin c)) (by positivity)
  obtain ⟨R,hR,hcover⟩ := separated_cone_cover u v rule K L
  refine ⟨R,C',c',hR,hC',hc',?_⟩
  intro p hp' hnorm hσ
  obtain ⟨i,j,hij⟩ := hcover p hp' hnorm hσ
  let a : Bool×Bool := (i,j)
  let h := (∫ ω, f a (g ω 0) ∂μ)-linearPotential p (w a)
  have hloss : M+P a+|∫ ω, f a (g ω 0) ∂μ|+|linearPotential p (w a)|≤linearPotential p (e a) := by
    have hL := le_finiteMax (fun a => M+P a+|∫ ω, f a (g ω 0) ∂μ|) a
    change L≤linearPotential p (e a)-|linearPotential p (w a)| at hij
    linarith
  refine ⟨h,?_⟩
  intro n hn x
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have he : {ω | ε< |(sampleGame (separatedMoves u v) g ω p).average rule n x-h|}=
      {ω | ε/2*n+ε/2*n< |(sampleGame (separatedMoves u v) g ω p).total rule n x-h*n|} := by
    ext ω
    simp only [Set.mem_setOf_eq,Game.average]
    rw [show (sampleGame (separatedMoves u v) g ω p).total rule n x/n-h=
      ((sampleGame (separatedMoves u v) g ω p).total rule n x-h*n)/n by field_simp,
      abs_div,abs_of_pos hn',lt_div_iff₀ hn']
    rw [show ε*(n:ℝ)=ε/2*n+ε/2*n by ring]
  rw [he]
  have ht := htail a p hloss x n (ε/2*n) (by positivity)
  apply ht.trans
  apply mul_le_mul (le_finiteMax C a) _ (Real.exp_pos _).le hC'.le
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_right (finiteMin_le c a) (show 0≤ε/2*n by positivity)
  dsimp [c']
  nlinarith

end
end FiniteRange.Games
