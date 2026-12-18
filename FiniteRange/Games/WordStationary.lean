import FiniteRange.Games.WordDeviation
import FiniteRange.Games.ProjectionHeight
import FiniteRange.Games.Stationarity

/-! S3: specialize the all-word estimate to the actual Euclidean lattice
and any bounded measurable entry of the stationary site vector. -/

open MeasureTheory ProbabilityTheory

namespace FiniteRange.Games

noncomputable section

variable {Ω I J A : Type*} [MeasurableSpace Ω] [Fintype A]
variable {d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem site_readout_identDistrib (g : Ω → PayoffField (Site d) I J)
    (hg : Measurable g) (hs : Stationary μ g)
    (f : SiteVector I J → ℝ) (hf : Measurable f) (x : Site d) :
    IdentDistrib (fun ω => f (g ω x)) (fun ω => f (g ω 0)) μ μ := by
  let L : PayoffField (Site d) I J → ℝ := fun G => f (G 0)
  have hL : Measurable L := hf.comp (measurable_pi_apply 0)
  have hshift : Measurable (fun ω y => g ω (y+x)) := measurable_pi_iff.mpr
    (fun y => (measurable_pi_apply (y+x)).comp hg)
  refine ⟨(hf.comp ((measurable_pi_apply x).comp hg)).aemeasurable,
    (hL.comp hg).aemeasurable,?_⟩
  have he := congrArg (Measure.map L) (hs x)
  rw [Measure.map_map hL hshift,Measure.map_map hL hg] at he
  simpa [L,Function.comp_def] using he

theorem lattice_all_word_deviation (g : Ω → PayoffField (Site d) I J)
    (hg : Measurable g) (hs : Stationary μ g)
    (hd : FiniteRangeDependence (fun x y => dist (embed x) (embed y)) μ g)
    (v : Site d) (hv : v≠0) (ex : A → Site d)
    (f : SiteVector I J → ℝ) (hf : Measurable f)
    {M : ℝ} (hM : 0≤M) (hb : ∀ᵐ ω ∂μ, ∀ x, |f (g ω x)|≤M)
    {η : ℝ} (hη : 0<η) :
    ∃ P C c : ℝ, 0≤P ∧ 0<C ∧ 0<c ∧ ∀ x : Site d, ∀ b≥0,
      μ.real {ω | ∃ w : List (Option A),
          η*(ordinarySites x (countedWord v ex w)).length+
          P*wordExceptions (heightWord (integerDot v) (countedWord v ex w))+b <
          |((ordinarySites x (countedWord v ex w)).map
            (fun y => f (g ω y)-∫ ω', f (g ω' 0) ∂μ)).sum|} ≤ C*Real.exp (-c*b) := by
  classical
  obtain ⟨ρ,hρ,hdep⟩ := hd
  let r := ρ+1
  let H := ‖embed v‖
  have hH : 0<H := norm_pos_iff.mpr (fun h => hv (embed_injective (h.trans embed_zero.symm)))
  obtain ⟨K,hK⟩ := exists_nat_gt (max 0 (H*r))
  have hK₀ : 0<K := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hK)
  have hKr : H*r≤K := (le_max_right _ _).trans hK.le
  let C := ∑ a : A, (integerDot v (ex a)).natAbs
  have hC (a : A) : -(C:ℤ)≤ integerDot v (ex a) := by
    have hc : (integerDot v (ex a)).natAbs≤C :=
      Finset.single_le_sum (f := fun a => (integerDot v (ex a)).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have hc' : ((integerDot v (ex a)).natAbs:ℤ)≤C := by exact_mod_cast hc
    have hh : -((integerDot v (ex a)).natAbs:ℤ)≤ integerDot v (ex a) := by omega
    omega
  have hI (x : Site d) : ∀ᵐ ω ∂μ, f (g ω x)∈Set.Icc (-M) M :=
    hb.mono (fun ω h => abs_le.mp (h x))
  have hi (x : Site d) : (∫ ω, f (g ω x) ∂μ)=∫ ω, f (g ω 0) ∂μ :=
    (site_readout_identDistrib g hg hs f hf x).integral_eq
  have hm (x : Site d) : |∫ ω, f (g ω x) ∂μ|≤M := by
    have hp := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => f (g ω x)) (C := M)
      (hb.mono fun ω h => by simpa [Real.norm_eq_abs] using h x)
    simpa [Real.norm_eq_abs] using hp
  have hcenter : ∀ᵐ ω ∂μ, ∀ x, |f (g ω x)-∫ ω',f (g ω' x) ∂μ|≤2*M := by
    filter_upwards [hb] with ω hω x
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hω x,hm x])
  have ht := all_word_deviation g (fun x y => dist (embed x) (embed y))
    (ρ := ρ) (r := r) (H := H) (by dsimp [r]; linarith) hH hdep
    (integerDot v) hK₀ hKr (integerDot_dist v) v ex C (integerDot_positive v hv) hC f hf hg
    M hI (B := 2*M) (by positivity) hcenter hη
  simpa only [hi] using ht

end
end FiniteRange.Games
