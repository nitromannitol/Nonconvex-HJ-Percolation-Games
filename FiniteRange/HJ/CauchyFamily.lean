import FiniteRange.HJ.CauchyEvolution
import FiniteRange.HJ.FinitePropagation

noncomputable section

namespace FiniteRange.HJ

open Set

variable {d : ℕ} {Ω : Type*}

/-- The full Cauchy estimates needed in D2 and the D5/D8 affine arguments.
Every estimate here is obtained from the deterministic hypotheses and the
explicit viscosity inputs. -/
structure CauchyFamily (H : Ω → Hamiltonian d) (S : Ω → Evolution d) : Prop where
  solves : ∀ ω, SolvesCauchy (H ω) (S ω)
  adds : ∀ ω, AddsConstants (S ω)
  semigroup : ∀ ω, IsEvolutionSemigroup (S ω)
  contraction : ∀ ω g f, UniformContinuous g → UniformContinuous f →
    ∀ e, (∀ x, |g x-f x| ≤ e) → ∀ x t, 0 ≤ t →
      |S ω t g x-S ω t f x| ≤ e
  bound : ∀ P ≥ 0, ∃ L A : ℝ, 0 ≤ L ∧ 0 ≤ A ∧
    (∀ ω g, SpatialLipschitz P g → ∀ t ≥ 0, SpatialLipschitz L (S ω t g)) ∧
    ∀ ω g, SpatialLipschitz P g → ∀ x s t, 0 ≤ s → 0 ≤ t →
      |S ω s g x-S ω t g x| ≤ A*|s-t|

/-- Uniform coercivity and the deterministic H bounds give a common
spatial radius and a common time bound, for all environments and all
data with the prescribed spatial Lipschitz constant. -/
theorem coercive_uniform_lipschitz_solutions (X1 : PerronX1 d)
    (H : Ω → Hamiltonian d) (hc : ∀ ω, Continuous (Function.uncurry (H ω)))
    (hcoer : UniformCoercivity H) (hb : ∀ P ≥ 1, ∃ A ≥ 0, MomentumBound H P A)
    (P : ℝ) (hP : 0 ≤ P) :
    ∃ L A : ℝ, P < L ∧ 0 ≤ A ∧ ∀ ω g, SpatialLipschitz P g →
      ∃ u : SpaceTime d → ℝ, IsCauchySolution (H ω) g u ∧
        (∀ x t, 0 ≤ t → |u (x,t)-g x| ≤ A*t) ∧
        (∀ t ≥ 0, SpatialLipschitz L (fun x => u (x,t))) ∧
        (∀ x s t, 0 ≤ s → 0 ≤ t → |u (x,s)-u (x,t)| ≤ A*|s-t|) := by
  obtain ⟨A,hA,hbound⟩ := hb (max P 1) (le_max_right _ _)
  obtain ⟨R,hR,hgap⟩ := hcoer (A+1)
  let L := max (P+1) R
  have hPL : P < L := (lt_add_one P).trans_le (le_max_left _ _)
  refine ⟨L,A,hPL,hA,?_⟩
  intro ω g hg
  exact coercive_cauchy_solution X1 (H ω) (hc ω) hP hA hPL hg
    (fun p x hp => hbound ω p x (hp.trans (le_max_left _ _)))
    (fun p x hp => hgap ω p x ((le_max_right _ _).trans hp))

theorem uniform_modulus_comparison {H : Ω → Hamiltonian d}
    (hm : UniformMomentumModulus H) (ω : Ω) {L : ℝ} (hL : 0 ≤ L) :
    UniformSpatialContinuityOn (H ω) {p | ‖p‖ ≤ L+1} ∧
      UniformMomentumContinuityOn (H ω) {p | ‖p‖ ≤ L+1} := by
  obtain ⟨θp,θx,hp,hx⟩ := hm (L+1) (by linarith)
  exact modulus_comparison_hypotheses θp θx (hp ω) (hx ω)

theorem coercive_CauchyFamily (X1 : PerronX1 d) (X2 : StabilityX2 d) (X9 : ApproximationX9 d)
    (H : Ω → Hamiltonian d) (hc : ∀ ω, Continuous (Function.uncurry (H ω)))
    (hcoer : UniformCoercivity H) (hm : UniformMomentumModulus H)
    (hb : ∀ P ≥ 1, ∃ A ≥ 0, MomentumBound H P A) :
    ∃ S : Ω → Evolution d, CauchyFamily H S := by
  have he := coercive_uniform_lipschitz_solutions X1 H hc hcoer hb
  have hLip : ∀ ω g, ∀ P ≥ 0, SpatialLipschitz P g →
      ∃ u, ComparableSolution (H ω) g u := by
    intro ω g P hP hg
    obtain ⟨L,A,hPL,hA,hs⟩ := he P hP
    obtain ⟨u,hu,_,hl,_⟩ := hs ω g hg
    have hL := hP.trans hPL.le
    obtain ⟨hx,hp⟩ := uniform_modulus_comparison hm ω hL
    exact ⟨u,comparable_of_lipschitz hL hx hp hu hl⟩
  have hall : ∀ ω g, UniformContinuous g → ∃ u, ComparableSolution (H ω) g u :=
    fun ω => cauchy_of_lipschitz_approximation X2 X9 (H ω) (hc ω) (hLip ω)
  choose S hsol hadd hsemi hcon using fun ω => evolution_of_comparable (hall ω)
  refine ⟨S,⟨hsol,hadd,hsemi,hcon,?_⟩⟩
  intro P hP
  obtain ⟨L,A,hPL,hA,hs⟩ := he P hP
  have hL := hP.trans hPL.le
  have hu : ∀ ω g, SpatialLipschitz P g → ∃ u : SpaceTime d → ℝ,
      (∀ x t, 0 ≤ t → S ω t g x = u (x,t)) ∧
      (∀ t ≥ 0, SpatialLipschitz L (fun x => u (x,t))) ∧
      (∀ x s t, 0 ≤ s → 0 ≤ t → |u (x,s)-u (x,t)| ≤ A*|s-t|) := by
    intro ω g hg
    obtain ⟨u,hu,_,hsp,htm⟩ := hs ω g hg
    obtain ⟨hx,hp⟩ := uniform_modulus_comparison hm ω hL
    have hcomp := comparable_of_lipschitz hL hx hp hu hsp
    have hsg := hsol ω g (spatialLipschitz_uniformContinuous hP hg)
    refine ⟨u,fun x t ht => le_antisymm (hcomp.orderRight _ _ hsg (fun _ => le_rfl) x t ht)
      (hcomp.orderLeft _ _ hsg (fun _ => le_rfl) x t ht),hsp,htm⟩
  refine ⟨L,A,hL,hA,?_,?_⟩
  · intro ω g hg t ht x y
    obtain ⟨u,hu,hl,_⟩ := hu ω g hg
    rw [hu x t ht,hu y t ht]
    exact hl t ht x y
  · intro ω g hg x s t hs ht
    obtain ⟨u,hu,_,htm⟩ := hu ω g hg
    rw [hu x s hs,hu x t ht]
    exact htm x s t hs ht

/-- Order between all uniformly continuous data follows by approximating
the lower trace by Lipschitz traces, using the actual uniform spatial
bound and letting the uniform approximation error decrease to zero. -/
theorem CauchyFamily.order (X9 : ApproximationX9 d)
    {H : Ω → Hamiltonian d} {S : Ω → Evolution d} (hS : CauchyFamily H S)
    (hm : UniformMomentumModulus H) (ω : Ω) {g f : Space d → ℝ}
    (hg : UniformContinuous g) (hf : UniformContinuous f) (hle : ∀ x, g x ≤ f x) :
    ∀ x t, 0 ≤ t → S ω t g x ≤ S ω t f x := by
  intro x t ht
  by_contra! hbad
  let e := (S ω t g x-S ω t f x)/3
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨u,P,hP,hu,hclose⟩ := X9 g hg e he
  obtain ⟨L,A,hL,hA,hsp,htm⟩ := hS.bound P hP
  have huc := spatialLipschitz_uniformContinuous hP hu
  obtain ⟨hHx,hHp⟩ := uniform_modulus_comparison hm ω hL
  have hcompar := comparable_of_lipschitz hL hHx hHp (hS.solves ω u huc) (hsp ω u hu)
  have hcmp := hcompar.oneSidedContraction (e := e) (hS.solves ω f hf)
    (fun y => by linarith [(abs_le.mp (hclose y)).2,hle y]) x t ht
  have hcon := hS.contraction ω u g huc hg e hclose x t ht
  change S ω t u x-S ω t f x ≤ e at hcmp
  dsimp [e] at hcmp hcon
  linarith [(abs_le.mp hcon).1]

/-- D2 one-sided supremum contraction of the actual evolution. -/
theorem CauchyFamily.oneSidedContraction (X9 : ApproximationX9 d)
    {H : Ω → Hamiltonian d} {S : Ω → Evolution d} (hS : CauchyFamily H S)
    (hm : UniformMomentumModulus H) (ω : Ω) {g f : Space d → ℝ}
    (hg : UniformContinuous g) (hf : UniformContinuous f) {e : ℝ}
    (he : ∀ x, g x-f x ≤ e) : ∀ x t, 0 ≤ t → S ω t g x-S ω t f x ≤ e := by
  intro x t ht
  have hcmp := hS.order X9 hm ω hg (hf.add uniformContinuous_const)
    (fun y => show g y ≤ f y+e by linarith [he y]) x t ht
  rw [hS.adds ω t ht f hf e] at hcmp
  linarith

/-- The uniform local propagation speed for a prescribed radius of
Lipschitz data under H1–H2. -/
theorem CauchyFamily.localOrder (X3 : ConeComparisonX3 d)
    {H : Ω → Hamiltonian d} {S : Ω → Evolution d} (hS : CauchyFamily H S)
    (hc : ∀ ω, Continuous (Function.uncurry (H ω))) (hreg : UniformRegularity H)
    (P : ℝ) (hP : 0 ≤ P) :
    ∃ M ≥ 1, ∃ L R : ℝ, 0 ≤ L ∧ L ≤ R ∧
      (∀ ω p q y, ‖p‖ ≤ R → ‖q‖ ≤ R → |H ω p y-H ω q y| ≤ M*‖p-q‖) ∧
      ∃ θ : Modulus, (∀ ω y z p, ‖p‖ ≤ R → |H ω p y-H ω p z| ≤ θ ‖y-z‖) ∧
      (∀ ω g, SpatialLipschitz P g → ∀ t ≥ 0, SpatialLipschitz L (S ω t g)) ∧
      ∀ ω, LocalOrder (S ω) P M := by
  obtain ⟨L,A,hL,hA,hsp,htm⟩ := hS.bound P hP
  let R := L+1
  obtain ⟨C,hC,θ,hLip,hmod⟩ := hreg R (by dsimp [R]; linarith)
  let M := max 1 C
  have hM : 1 ≤ M := le_max_left _ _
  have hM' : ∀ ω p q y, ‖p‖ ≤ R → ‖q‖ ≤ R → |H ω p y-H ω q y| ≤ M*‖p-q‖ :=
    fun ω p q y hp hq => (hLip ω y p q hp hq).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  refine ⟨M,hM,L,R,hL,by dsimp [R]; linarith,hM',θ,hmod,hsp,?_⟩
  intro ω
  exact localOrder_of_cauchy X3 hP (zero_lt_one.trans_le hM) hL (by dsimp [R]; linarith)
    (hc ω) (fun y p q => hM' ω p q y) θ (hmod ω) (hS.solves ω) (hsp ω)

/-- The precise growth estimate for arbitrary uniformly continuous data
in the deterministic affine-reduction theorem X10. -/
theorem CauchyFamily.trace_growth (X9 : ApproximationX9 d)
    {H : Ω → Hamiltonian d} {S : Ω → Evolution d} (hS : CauchyFamily H S)
    (ω : Ω) (g : Space d → ℝ) (hg : UniformContinuous g) :
    ∀ a > (0:ℝ), ∃ A ≥ 0, ∀ t ≥ 0, ∀ x, |S ω t g x-g x| ≤ a+A*t := by
  intro a ha
  obtain ⟨f,P,hP,hf,hclose⟩ := X9 g hg (a/2) (half_pos ha)
  obtain ⟨L,A,hL,hA,hsp,htm⟩ := hS.bound P hP
  have hfu := spatialLipschitz_uniformContinuous hP hf
  refine ⟨A,hA,?_⟩
  intro t ht x
  have hcon := hS.contraction ω g f hg hfu (a/2) (fun x => by rw [abs_sub_comm]; exact hclose x) x t ht
  have hf' := htm ω f hf x t 0 ht le_rfl
  rw [(hS.semigroup ω).1 f hfu,sub_zero,abs_of_nonneg ht] at hf'
  have ht' := abs_sub_le (S ω t g x) (S ω t f x) (g x)
  have hf'' := abs_sub_le (S ω t f x) (f x) (g x)
  linarith [hclose x]

end FiniteRange.HJ
