import FiniteRange.Games.Assembly.CenteredTruncation
import FiniteRange.Games.Assembly.LineRootLaw
import FiniteRange.Games.Continuity

/-! L1. The canonical rational supremum of positive differences is a
stationary integrable cost under the weaker positive-probability
finite-centered-means hypothesis. -/
open Filter Set Topology MeasureTheory
open scoped ENNReal BigOperators
namespace FiniteRange.Games
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def lineCanonicalCost (F : ℚ→Ω→ℤ→ℝ) (m : ℤ) (ω : Ω) (x : ℤ) : ℝ≥0∞ :=
  ⨆ θ : {r : ℚ | 0<r ∧ r<1}, ENNReal.ofReal (F θ.val ω x-F θ.val ω (x+m))

theorem lineCanonicalCost_integrable
    (T : Ω→Ω) (hT : Ergodic T μ) (hX6 : X6Pointwise μ)
    (shift : ℤ→Ω→Ω) (hpos : ∀ j : ℕ, T^[j]=shift (j:ℤ))
    (hpres : ∀ k, MeasurePreserving (shift k) μ μ)
    (F : ℚ→Ω→ℤ→ℝ) (m : ℤ) {M : ℝ} (hM : 0≤M)
    (hmes : ∀ θ : ℚ, 0<θ → ∀ x, AEMeasurable (fun ω => F θ ω x) μ)
    (hstat : ∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ k x, F θ (shift k ω) x=F θ ω (x+k))
    (hbound : ∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ x, |(θ:ℝ)*F θ ω x|≤M)
    (hweak : 0<μ {ω | ∃ δ>0, ∃ K : ℤ→ℝ,
      (∀ x, 0≤K x) ∧
      (∀ θ : ℚ, 0<θ → (θ:ℝ)<δ → ∀ x, F θ ω x-F θ ω (x+m)≤K x) ∧
      ∃ B≥(0:ℝ), ∃ᶠ R : ℕ in atTop,
        (∑ k∈Finset.Icc (-(R:ℤ)) (R:ℤ), K k)≤B*((R:ℝ)+1)}) :
    (∀ x, Integrable (fun ω => (lineCanonicalCost F m ω x).toReal) μ) ∧
    (∀ᵐ ω ∂μ, ∀ x, lineCanonicalCost F m ω x≠∞ ∧
      ∀ θ : ℚ, 0<θ → θ<1 →
        F θ ω x-F θ ω (x+m)≤(lineCanonicalCost F m ω x).toReal) ∧
    ∀ᵐ ω ∂μ, ∀ k x, lineCanonicalCost F m (shift k ω) x=lineCanonicalCost F m ω (x+k) := by
  let X := lineCanonicalCost F m
  have hX : AEMeasurable (fun ω => X ω 0) μ := by
    apply AEMeasurable.iSup
    intro θ
    exact ((hmes θ.val θ.property.1 0).sub (hmes θ.val θ.property.1 (0+m))).ennreal_ofReal
  have hstatX : ∀ᵐ ω ∂μ, ∀ k x, X (shift k ω) x=X ω (x+k) := by
    filter_upwards [hstat] with ω hw k x
    unfold X lineCanonicalCost
    congr 1
    funext θ
    rw [hw θ.val θ.property.1 k x,hw θ.val θ.property.1 k (x+m)]
    rw [show x+m+k=x+k+m by abel]
  have hpositive : 0<μ {ω | ∃ B≥(0:ℝ), ∃ᶠ R : ℕ in atTop, ∀ n : ℕ,
      (∑ k∈Finset.Icc (-(R:ℤ)) (R:ℤ), (min (X ω k) (n:ℝ≥0∞)).toReal)≤B*((R:ℝ)+1)} := by
    apply hweak.trans_le
    apply measure_mono_ae
    filter_upwards [hbound] with ω hw hω
    obtain ⟨δ,hδ,K,hK,hcost,B,hB,hfreq⟩ := hω
    let C := 2*M/δ
    have hC : 0≤C := by dsimp [C]; positivity
    have hXbound : ∀ x, X ω x≤ENNReal.ofReal (K x+C) := by
      intro x
      apply iSup_le
      intro θ
      apply ENNReal.ofReal_le_ofReal
      have hθ : 0<(θ.val:ℝ) := by exact_mod_cast θ.property.1
      by_cases ht : (θ.val:ℝ)<δ
      · exact (hcost θ.val θ.property.1 ht x).trans (le_add_of_nonneg_right hC)
      · have hh (y : ℤ) : |F θ.val ω y|≤M/(θ.val:ℝ) := by
          have hh := hw θ.val θ.property.1 y
          rw [abs_mul,abs_of_pos hθ] at hh
          exact (le_div_iff₀ hθ).mpr (by linarith only [hh])
        have h₁ := (abs_le.mp (hh x)).2
        have h₂ := (abs_le.mp (hh (x+m))).1
        have h₃ := div_le_div_of_nonneg_left hM hδ (le_of_not_gt ht)
        dsimp [C]
        rw [mul_div_assoc]
        linarith only [h₁,h₂,h₃,hK x]
    have htrunc (x : ℤ) (n : ℕ) : (min (X ω x) (n:ℝ≥0∞)).toReal≤K x+C := by
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((min_le_left (X ω x) (n:ℝ≥0∞)).trans (hXbound x))
      rwa [ENNReal.toReal_ofReal (add_nonneg (hK x) hC)] at hh
    refine ⟨B+2*C,by positivity,hfreq.mono fun R hR n => ?_⟩
    let S := Finset.Icc (-(R:ℤ)) (R:ℤ)
    have hcard : (S.card:ℝ)≤2*((R:ℝ)+1) := by
      have hh : S.card≤2*(R+1) := by
        dsimp [S]
        rw [Int.card_Icc]
        omega
      exact_mod_cast hh
    calc
      _ ≤ ∑ k∈S, (K k+C) := Finset.sum_le_sum fun k _ => htrunc k n
      _ = (∑ k∈S, K k)+(S.card:ℝ)*C := by rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hcard hC
        nlinarith only [hR,hh]
  obtain ⟨hfinite,hint⟩ :=
    stationary_cost_integrable_from_truncations T hT hX6 shift hpos X hX hstatX hpositive
  have hfin : ∀ᵐ ω ∂μ, ∀ x, X ω x≠∞ := by
    apply ae_all_iff.mpr
    intro x
    filter_upwards [(hpres x).quasiMeasurePreserving.ae hfinite,hstatX] with ω hw hs
    rw [hs x 0,zero_add] at hw
    exact hw
  refine ⟨fun x => ?_,?_,hstatX⟩
  · apply ((hpres x).integrable_comp_of_integrable hint).congr
    filter_upwards [hstatX] with ω hs
    change (X (shift x ω) 0).toReal=(X ω x).toReal
    rw [hs x 0,zero_add]
  · filter_upwards [hfin] with ω hf x
    refine ⟨hf x,fun θ hθ hθ' => ?_⟩
    by_cases h : 0≤F θ ω x-F θ ω (x+m)
    · have hh : ENNReal.ofReal (F θ ω x-F θ ω (x+m))≤X ω x :=
        le_iSup (fun (θ : {r : ℚ | 0<r ∧ r<1}) => ENNReal.ofReal (F θ.val ω x-F θ.val ω (x+m))) ⟨θ,hθ,hθ'⟩
      have he := ENNReal.toReal_mono (hf x) hh
      rwa [ENNReal.toReal_ofReal h] at he
    · exact (le_of_not_ge h).trans ENNReal.toReal_nonneg

end
end FiniteRange.Games
