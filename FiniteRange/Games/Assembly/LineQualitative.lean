import FiniteRange.Games.Assembly.LineNoGap
import FiniteRange.Games.Assembly.LineUniformTransfer

/-! L1–L6. The full fixed-coefficient qualitative conclusion.
A single event controls each proportional interval for both normalized
evaluations, with one deterministic effective value. -/
open Filter Topology MeasureTheory Set
namespace FiniteRange.Games
noncomputable section
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem stationary_line_qualitative
    (T U : Ω≃ᵐΩ) (hT : MeasurePreserving T μ μ) (hU : Ergodic U μ)
    (shift : ℤ→Ω→Ω) (hpos : ∀ n : ℕ, shift (n:ℤ)=T^[n])
    (hneg : ∀ n : ℕ, shift (-(n:ℤ))=T.symm^[n]) (hX6 : X6Pointwise μ)
    (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (rule : Rule) (K : Ω→ℤ→ℝ)
    (hdist : ∀ x y : ℤ, dist x y=|((y-x:ℤ):ℝ)|)
    {M : ℝ} (hM : 0≤M) {m : ℤ} (hm : 0<m)
    (hUpos : ∀ n : ℕ, U^[n]=shift ((n:ℤ)*m))
    (hUneg : ∀ n : ℕ, U.symm^[n]=shift (-((n:ℤ)*m)))
    {D : ℕ} (hD : 1≤D) (hmove : ∀ i j, |(q i j:ℝ)|≤D)
    (hg : Measurable g) (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    (hstatG : ∀ᵐ ω ∂μ, ∀ k x i j, g (shift k ω) x i j=g ω (x+k) i j)
    (hstatK : ∀ᵐ ω ∂μ, ∀ k x, K (shift k ω) x=K ω (x+k))
    (hKi : ∀ x, Integrable (fun ω => K ω x) μ)
    (hK : ∀ᵐ ω ∂μ, ∀ x, 0≤K ω x)
    (hcost : ∀ᵐ ω ∂μ, ∃ δ>0, ∀ θ : ℚ, 0<θ → (θ:ℝ)<δ →
      ∀ x, (latticeGame q (g ω)).resolvent rule θ x-
        (latticeGame q (g ω)).resolvent rule θ (x+m)≤K ω x) :
    ∃ h : ℝ, |h|≤M ∧ ∀ᵐ ω ∂μ,
      (∀ A≥0, ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ x : ℤ,
        |(x:ℝ)|≤A*n → |(latticeGame q (g ω)).average rule n x-h|≤ε) ∧
      (∀ A≥0, ∀ ε>0, ∀ᶠ t : ℝ in atTop, ∀ x : ℤ,
        |(x:ℝ)|≤A*t → |(latticeGame q (g ω)).discountValue rule (1/t) x-h|≤ε) := by
  let F := fun (θ : ℚ) ω => (latticeGame q (g ω)).resolvent rule θ
  have hTerg := line_unit_ergodic T U hT hU shift hm hpos hUpos
  obtain ⟨hmes,hstat,hbound⟩ := line_resolvent_family q g rule shift hM hg hpay hstatG
  have hstat1 : ∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ x, F θ (T ω) x=F θ ω (x+1) := by
    filter_upwards [hstat] with ω hw θ hθ x
    have hh := hw θ hθ 1 x
    have he : shift 1=(T:Ω→Ω) := by simpa only [Nat.cast_one,Function.iterate_one] using hpos 1
    rwa [he] at hh
  have hno : ∀ l u : ℝ, l<u → (∀ᵐ ω ∂μ, LineFrequentLow F l ω) →
      (∀ᵐ ω ∂μ, LineFrequentLow (fun θ ω x => -F θ ω x) (-u) ω) → False := by
    intro l u hlu hlo hhi
    let a := (l+u)/2
    let η := (u-l)/12
    have hη : 0<η := by dsimp [η]; positivity
    have hleft : l<a-5*η := by dsimp [a,η]; linarith only [hlu]
    have hright : -u< -a-5*η := by dsimp [a,η]; linarith only [hlu]
    have hlo' : ∀ᵐ ω ∂μ, LineFrequentLow F (a-5*η) ω := by
      filter_upwards [hlo] with ω hw
      obtain ⟨C,hC⟩ := hw
      refine ⟨C,fun N => ?_⟩
      obtain ⟨θ,x,hθ,hθ',hx,hval⟩ := hC N
      exact ⟨θ,x,hθ,hθ',hx,hval.trans hleft⟩
    have hhi' : ∀ᵐ ω ∂μ, LineFrequentLow (fun θ ω x => -F θ ω x) (-a-5*η) ω := by
      filter_upwards [hhi] with ω hw
      obtain ⟨C,hC⟩ := hw
      refine ⟨C,fun N => ?_⟩
      obtain ⟨θ,x,hθ,hθ',hx,hval⟩ := hC N
      exact ⟨θ,x,hθ,hθ',hx,hval.trans hright⟩
    exact stationary_line_no_gap T U hT hU shift hpos hneg hX6 q g rule K hη hM hm
      hUpos hUneg hD hmove hg hpay hstatG hstatK hKi hK hcost hlo' hhi'
  obtain ⟨h,hh,hconv⟩ := line_deterministic_level T hTerg 1 F hM hmes hstat1 hbound hno
  refine ⟨h,hh,?_⟩
  filter_upwards [hconv,hpay] with ω hw hpay
  have hmoves : ∀ x i j, dist ((latticeGame q (g ω)).next x i j) x≤(D:ℝ) := by
    intro x i j
    change dist (x+q i j) x≤_
    rw [hdist,show x-(x+q i j)= -(q i j) by abel,Int.cast_neg,abs_neg]
    exact hmove i j
  exact line_real_transfer (latticeGame q (g ω)) rule hdist (Nat.cast_nonneg _) hM
    hpay hmoves (rational_line_to_real (latticeGame q (g ω)) rule hM hpay hw)

end
end FiniteRange.Games
