import FiniteRange.Games.OrientedConcentration
import FiniteRange.Games.ProjectionHeight
import FiniteRange.Games.Stationarity

/-! O1: specialize the revealing-layer argument to the actual lattice
field and integer projection. The range separation follows directly
from the Euclidean norm bound on projected height differences. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace FiniteRange.Games

noncomputable section

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable {d : ℕ}

theorem subGaussian_gaussian_tail {Y : Ω → ℝ} {v : ℝ≥0} (hv : 0<v)
    (hY : HasSubgaussianMGF Y v μ) {s : ℝ} (hs : 0≤s) :
    μ.real {ω | s< |Y ω|}≤2*Real.exp (-(s^2)/(2*v)) := by
  have hv' : 0<(v:ℝ) := by exact_mod_cast hv
  have ht := subGaussian_absolute_tail (s := s) hY (t := s/v) (div_nonneg hs hv'.le)
  convert ht using 2
  congr 1
  field_simp
  ring

set_option maxHeartbeats 1000000 in
/-- A strict integer orientation yields Gaussian tails with deterministic
constants uniform in the starting site, horizon and tilt. `M` need
only be positive, so a zero original bound can be enlarged. -/
theorem strictly_oriented_tail (q : I → J → Site d) (u : Site d)
    (hstep : ∀ i j, 1≤ integerDot u (q i j))
    (g : Ω → PayoffField (Site d) I J) (hg : Measurable g)
    (hd : FiniteRangeDependence (fun x y => dist (embed x) (embed y)) μ g)
    {M : ℝ} (hM : 0<M) (hb : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M) :
    ∃ c : ℝ, 0<c ∧ ∀ p : Space d, ∀ rule : Rule, ∀ n : ℕ, 0<n → ∀ x : Site d, ∀ s≥0,
      μ.real {ω | s< |(sampleGame q g ω p).total rule n x-
        ∫ ω', (sampleGame q g ω' p).total rule n x ∂μ|} ≤ 2*Real.exp (-c*s^2/n) := by
  classical
  obtain ⟨ρ,hρ,hdep⟩ := hd
  have hu : u≠0 := by
    intro he
    subst u
    have h := hstep (Classical.choice (inferInstance : Nonempty I)) (Classical.choice (inferInstance : Nonempty J))
    simp [integerDot] at h
  let H := ‖embed u‖
  have hH : 0<H := norm_pos_iff.mpr fun h => hu (embed_injective (h.trans embed_zero.symm))
  obtain ⟨R,hR⟩ := exists_nat_gt (H*ρ)
  let U := ∑ ij : I×J, (integerDot u (q ij.1 ij.2)).natAbs
  have hU (i : I) (j : J) : integerDot u (q i j)≤U := by
    have h : (integerDot u (q i j)).natAbs≤U := Finset.single_le_sum
      (f := fun ij : I×J => (integerDot u (q ij.1 ij.2)).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i,j))
    have hh : ((integerDot u (q i j)).natAbs:ℤ)≤U := by exact_mod_cast h
    omega
  let L := 2*M*(R+1)
  let c := 1/(2*((U:ℝ)+1)*L^2)
  refine ⟨c,by dsimp [c,L]; positivity,?_⟩
  intro p rule n hn x s hs
  let cost := fun i j => linearPotential p (q i j)
  let C := ∑ ij : I×J, |cost ij.1 ij.2|
  have hC : 0≤C := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hcost (i : I) (j : J) : |cost i j|≤C := Finset.single_le_sum
    (f := fun ij : I×J => |cost ij.1 ij.2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (i,j))
  have hsep (k : ℕ) : SeparatedBy (fun y z => dist (embed y) (embed z)) ρ
      (revealedLevels (integerDot u) x (k+1)) (futureLevels (integerDot u) x k R) := by
    let r := (R:ℝ)/H
    have hr : ρ<r := (lt_div_iff₀ hH).mpr (by linarith [hR])
    refine ⟨r,hr,?_⟩
    intro y hy z hz
    have hlev : (R:ℤ)≤ |integerDot u y-integerDot u z| := by
      dsimp [revealedLevels,futureLevels] at hy hz
      have hy' := hy.2
      rw [abs_of_nonpos (by omega)]
      omega
    have hlev' : (R:ℝ)≤ |((integerDot u y-integerDot u z:ℤ):ℝ)| := by exact_mod_cast hlev
    exact (div_le_iff₀ hH).mpr (by linarith [hlev'.trans (integerDot_dist u y z)])
  have hmgf := oriented_total_mgf q g hg (integerDot u) U R (fun i j => ⟨hstep i j,hU i j⟩)
    M hM hb cost C hC hcost rule n x (fun k => hdep _ _ (hsep k))
  have hv : 0< (⟨((U*n+1:ℕ):ℝ)*(2*M*(R+1))^2,by positivity⟩ : ℝ≥0) := by
    change 0<((U*n+1:ℕ):ℝ)*(2*M*(R+1))^2
    positivity
  have ht := subGaussian_gaussian_tail hv hmgf hs
  have he : (fun ω => (latticeGame q (fun y i j => g ω y i j-cost i j)).total rule n x)=
      (fun ω => (sampleGame q g ω p).total rule n x) := rfl
  simp_rw [← he]
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  change -(s^2)/(2*(((U*n+1:ℕ):ℝ)*L^2))≤-c*s^2/n
  rw [← mul_assoc]
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hden : 2*((U*n+1:ℕ):ℝ)*L^2≤2*((U:ℝ)+1)*L^2*n := by push_cast; nlinarith
  rw [show -c*s^2/n = -(s^2)/(2*((U:ℝ)+1)*L^2*n) by dsimp [c]; field_simp]
  rw [neg_div,neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by dsimp [L]; positivity) hden)

end
end FiniteRange.Games
