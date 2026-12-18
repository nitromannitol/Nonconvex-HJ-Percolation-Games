import FiniteRange.Games.Assembly.RationalLowRoots
import FiniteRange.Games.Assembly.LineDiscountTransfer
import FiniteRange.Games.RandomField

/-! L2: specialize the weighted mark argument to the genuine normalized
discounts and their resolvents on the stationary integer line. -/
open Filter Topology MeasureTheory
namespace FiniteRange.Games
noncomputable section
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem lattice_shift_evaluation (q : I→J→ℤ) (g : ℤ→I→J→ℝ)
    (z : ℤ) (rule : Rule) (a b : ℝ) (n : ℕ) (x : ℤ) :
    (latticeGame q (fun y => g (y+z))).evaluation rule a b n x=
      (latticeGame q g).evaluation rule a b n (x+z) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Game.evaluation_succ,Game.evaluation_succ,Game.bellman,Game.bellman]
    congr 1
    funext i j
    have hr : (latticeGame q (fun y => g (y+z))).reward x i j=
        (latticeGame q g).reward (x+z) i j := rfl
    rw [hr,ih]
    have hstep : (latticeGame q (fun y => g (y+z))).next x i j+z=
        (latticeGame q g).next (x+z) i j := by
      change x+q i j+z=x+z+q i j
      abel
    rw [hstep]

theorem lattice_shift_resolvent (q : I→J→ℤ) (g : ℤ→I→J→ℝ)
    (z : ℤ) (rule : Rule) (θ : ℝ) (x : ℤ) :
    (latticeGame q (fun y => g (y+z))).resolvent rule θ x=
      (latticeGame q g).resolvent rule θ (x+z) := by
  unfold Game.resolvent Game.discountValue Game.discountTrunc
  simp_rw [lattice_shift_evaluation]

theorem stationary_line_positive_low_roots
    (T : Ω≃ᵐΩ) (hT : MeasurePreserving T μ μ)
    (shift : ℤ→Ω→Ω) (hpos : ∀ n : ℕ, shift (n:ℤ)=T^[n])
    (hneg : ∀ n : ℕ, shift (-(n:ℤ))=T.symm^[n]) (hX6 : X6Pointwise μ)
    (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (rule : Rule) (K : Ω→ℤ→ℝ)
    {a η ε M : ℝ} (hη : 0<η) (hε : 0<ε) (hM : 0≤M) {m : ℤ} (hm : 0<m)
    (hg : Measurable g) (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    (hstatG : ∀ᵐ ω ∂μ, ∀ k x i j, g (shift k ω) x i j=g ω (x+k) i j)
    (hstatK : ∀ᵐ ω ∂μ, ∀ k x, K (shift k ω) x=K ω (x+k))
    (hKi : Integrable (fun ω => K ω (-m)) μ)
    (hK : ∀ᵐ ω ∂μ, ∀ x, 0≤K ω x)
    (hcost : ∀ᵐ ω ∂μ, ∃ δ>0, ∀ θ : ℚ, 0<θ → (θ:ℝ)<δ →
      ∀ x, (latticeGame q (g ω)).resolvent rule θ x-
        (latticeGame q (g ω)).resolvent rule θ (x+m)≤K ω x)
    (hgap : ∀ᵐ ω ∂μ, ∃ C≥0, ∀ t>0, ∃ (θ : ℚ) (r : ℤ), 0<θ ∧ (θ:ℝ)<t ∧
      |(r:ℝ)|≤C/(θ:ℝ) ∧ (θ:ℝ)*(latticeGame q (g ω)).resolvent rule θ r<a-5*η) :
    0<μ {ω | ∀ N : ℕ,
      RationalLowMark (fun θ ω => (latticeGame q (g ω)).resolvent rule θ) a η ε N ω 0} := by
  let F := fun (θ : ℚ) ω => (latticeGame q (g ω)).resolvent rule θ
  have hF (θ : ℚ) (hθ : 0<θ) (x : ℤ) : AEMeasurable (fun ω => F θ ω x) μ := by
    have hθ' : 0<(θ:ℝ) := by exact_mod_cast hθ
    let rate := (θ:ℝ)/(1+θ)
    have hr : 0<rate := by dsimp [rate]; positivity
    have hr' : rate≤1 := (div_le_iff₀ (by positivity : 0<(1+(θ:ℝ)))).mpr
      (by linarith only [hθ'])
    exact (aemeasurable_discountValue (fun x i j => x+q i j) g μ hg rule hr hr' hM hpay x).div_const _
  have hFstat : ∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ k x, F θ (shift k ω) x=F θ ω (x+k) := by
    filter_upwards [hstatG] with ω hω θ hθ k x
    have he : g (shift k ω)=fun x => g ω (x+k) := by
      funext x i j
      exact hω k x i j
    dsimp [F]
    rw [he,lattice_shift_resolvent]
  have hbound : ∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ x, |(θ:ℝ)*F θ ω x|≤M := by
    filter_upwards [hpay] with ω hw θ hθ x
    have hθ' : 0<(θ:ℝ) := by exact_mod_cast hθ
    let rate := (θ:ℝ)/(1+θ)
    have hr : 0<rate := by dsimp [rate]; positivity
    have hr' : rate≤1 := (div_le_iff₀ (by positivity : 0<(1+(θ:ℝ)))).mpr
      (by linarith only [hθ'])
    have he : (θ:ℝ)*F θ ω x=(latticeGame q (g ω)).discountValue rule rate x := by
      dsimp [F,Game.resolvent,rate]
      field_simp [hθ'.ne']
    rw [he]
    exact (latticeGame q (g ω)).discountValue_bound rule hr hr' hM hw x
  exact positive_rational_low_roots T hT shift hpos hneg hX6 F K hη hε hM hm
    hF hFstat hstatK hKi hK hbound hcost hgap

end
end FiniteRange.Games
