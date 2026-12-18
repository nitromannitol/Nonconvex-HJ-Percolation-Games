import FiniteRange.Games.Assembly.LineHorizonFamily
import FiniteRange.Games.Assembly.RootRecurrence

/-! L5. The weighted rational roots select actual increasing integer ages
for a finite-horizon profile. The factor between rational and integer
normalizations is at most two. -/
open MeasureTheory Filter Topology
namespace FiniteRange.Games
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem line_horizon_roots
    (T U : Ω≃ᵐΩ) (hT : MeasurePreserving T μ μ) (hU : Ergodic U μ)
    (shift : ℤ→Ω→Ω) (hpos : ∀ n : ℕ, shift (n:ℤ)=T^[n])
    (hneg : ∀ n : ℕ, shift (-(n:ℤ))=T.symm^[n]) (hX6 : X6Pointwise μ)
    (F : ℕ→Ω→ℤ→ℝ) (K : Ω→ℤ→ℝ)
    {η ε M : ℝ} (hη : 0<η) (hε : 0<ε) (hM : 0≤M) {m : ℤ} (hm : 0<m)
    (hUpos : ∀ n : ℕ, U^[n]=shift ((n:ℤ)*m))
    (hmeas : ∀ n x, Measurable (fun ω => F n ω x))
    (hstat : ∀ᵐ ω ∂μ, ∀ n k x, F n (shift k ω) x=F n ω (x+k))
    (hbound : ∀ᵐ ω ∂μ, ∀ n x, |F n ω x|≤M*n)
    (hstatK : ∀ᵐ ω ∂μ, ∀ k x, K (shift k ω) x=K ω (x+k))
    (hKi : Integrable (fun ω => K ω (-m)) μ)
    (hK : ∀ᵐ ω ∂μ, ∀ x, 0≤K ω x)
    (hcost : ∀ᵐ ω ∂μ, ∀ n x, F n ω x-F n ω (x+m)≤K ω x)
    (hgap : ∀ᵐ ω ∂μ, ∃ C≥0, ∀ t>0, ∃ (θ : ℚ) (r : ℤ),
      0<θ ∧ (θ:ℝ)<t ∧ |(r:ℝ)|≤C/(θ:ℝ) ∧
      (θ:ℝ)*lineAgeFamily F θ ω r< -3*η) :
    ∀ᵐ ω ∂μ, ∃ (k : ℕ) (N : ℕ→ℕ), (∀ j, 0<N j) ∧ Tendsto N atTop atTop ∧
      (∀ j, F (N j) ω ((k:ℤ)*m)≤ -2*η*(N j:ℝ)) ∧
      ∀ j z, z≤(k:ℤ)*m → -(2*ε)*((k:ℝ)*m-z)≤
        F (N j) ω z-F (N j) ω ((k:ℤ)*m) := by
  let Q := lineAgeFamily F
  obtain ⟨hmes,hstatQ,hboundQ⟩ := lineAgeFamily_laws F shift hM hmeas hstat hbound
  have hcostQ : ∀ᵐ ω ∂μ, ∃ δ>0, ∀ θ : ℚ, 0<θ → (θ:ℝ)<δ →
      ∀ x, Q θ ω x-Q θ ω (x+m)≤K ω x := by
    filter_upwards [hcost,hK] with ω hw hK
    exact ⟨1,one_pos,fun θ hθ _ x => lineAgeFamily_cost F hθ ω x (x+m) (hK x) (hw _ x)⟩
  have hg : ∀ᵐ ω ∂μ, ∃ C≥0, ∀ t>0, ∃ (θ : ℚ) (r : ℤ),
      0<θ ∧ (θ:ℝ)<t ∧ |(r:ℝ)|≤C/(θ:ℝ) ∧ (θ:ℝ)*Q θ ω r<2*η-5*η := by
    filter_upwards [hgap] with ω hw
    obtain ⟨C,hC,hh⟩ := hw
    refine ⟨C,hC,fun t ht => ?_⟩
    obtain ⟨θ,r,hθ,hθ',hr,hval⟩ := hh t ht
    exact ⟨θ,r,hθ,hθ',hr,by linarith only [hval]⟩
  have hp := positive_rational_low_roots T hT shift hpos hneg hX6 Q K
    (a := 2*η) hη hε hM hm hmes hstatQ hstatK hKi hK hboundQ hcostQ hg
  filter_upwards [rational_mark_recurrence U hU hX6 shift m hUpos Q hmes hstatQ hp] with ω hw
  obtain ⟨k,hk⟩ := hw
  obtain ⟨θ,hθ,hθ0,hroot⟩ := rational_root_sequence Q (2*η) η ε ω ((k:ℤ)*m) hk one_pos
  let N := fun j => lineAge (θ j)
  have hval (j : ℕ) : (θ j:ℝ)*Q (θ j) ω ((k:ℤ)*m)< -2*η := by linarith only [(hroot j).1]
  refine ⟨k,N,fun j => lineAge_pos (hθ j).1,lineAge_top (fun j => (hθ j).1) hθ0,?_,?_⟩
  · intro j
    have hnorm := lineAgeFamily_normalized F (hθ j).1 ω ((k:ℤ)*m)
    have hh := hval j
    change _*lineAgeFamily F _ _ _ < _ at hh
    rw [hnorm] at hh
    exact ((div_lt_iff₀ (show 0<(N j:ℝ) by exact_mod_cast lineAge_pos (hθ j).1)).mp hh).le
  · intro j z hz
    have hh := (lineAgeFamily_unscale_root F (hθ j).1 (hθ j).2.le ω z ((k:ℤ)*m)
      hε.le (hval j) ((hroot j).2 z hz) hz).2
    push_cast at hh
    exact hh

end
end FiniteRange.Games
