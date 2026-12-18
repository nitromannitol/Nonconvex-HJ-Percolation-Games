import FiniteRange.Games.TreeTotal
import FiniteRange.Games.LayerFunctional
import FiniteRange.Games.OrientedTail

/-! O1: Gaussian horizon concentration for a finite observed tree with
positive expected integer progress under every pair of pure plans.
Backward jumps are allowed. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal Classical

namespace FiniteRange.Games

noncomputable section

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype A] [Nonempty A] {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem tree_oriented_tail (tree : TurnTree A) (q : A → Site d) (u : Site d) {a : ℝ}
    (ha : 0<a) (hgain : ∀ p : TurnTree.MaxTurnPlan tree, ∀ r : TurnTree.MinTurnPlan tree,
      a≤tree.planValue (fun l => linearPotential (embed u) (q l)) p r)
    (g : Ω → PayoffField (Site d) A Unit) (hg : Measurable g)
    (hd : FiniteRangeDependence (fun x y => dist (embed x) (embed y)) μ g)
    {M : ℝ} (hM : 0<M) (hb : ∀ᵐ ω ∂μ, ∀ x l, |g ω x l ()|≤M) :
    ∃ c : ℝ, 0<c ∧ ∀ p : Space d, ∀ n : ℕ, 0<n → ∀ x : Site d, ∀ s≥0,
      μ.real {ω | s< |tree.total q (fun y l => g ω y l ()-linearPotential p (q l)) n x-
        ∫ ω', tree.total q (fun y l => g ω' y l ()-linearPotential p (q l)) n x ∂μ|}≤
        2*Real.exp (-c*s^2/n) := by
  classical
  obtain ⟨ρ,hρ,hdep⟩ := hd
  have hu : u≠0 := by
    intro he
    subst u
    let f : A → ℝ := fun _ => 0
    have hf : (fun l : A => linearPotential (embed (0:Site d)) (q l))=f := by
      funext l; simp [f,embed_zero,linearPotential]
    have h := hgain (tree.maxPlan f) (tree.minPlan f)
    rw [hf] at h
    have hz : tree.planValue f (tree.maxPlan f) (tree.minPlan f)=0 := by
      simpa [f] using tree.planValue_affine (tree.maxPlan f) (tree.minPlan f) f 0 0
    linarith
  let H := ‖embed u‖
  have hH : 0<H := norm_pos_iff.mpr fun h => hu (embed_injective (h.trans embed_zero.symm))
  obtain ⟨R,hR⟩ := exists_nat_gt (H*ρ)
  let U := ∑ l : A, (integerDot u (q l)).natAbs
  have hU (l : A) : |integerDot u (q l)|≤(U:ℤ) := by
    have h : (integerDot u (q l)).natAbs≤U := Finset.single_le_sum
      (f := fun l => (integerDot u (q l)).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  obtain ⟨t,r,ht,hr,hr',hcontract⟩ := tree.positive_progress_mgf
    (fun l => linearPotential (embed u) (q l)) ha (show 0<(U:ℝ)+1 by positivity)
    (fun l => by rw [← integerDot_real]; exact (by exact_mod_cast hU l : |(integerDot u (q l):ℝ)|≤(U:ℝ)).trans (by linarith)) hgain
  let L := M*(Real.exp (t*R)/(1-r))
  have hL : 0<L := by dsimp [L]; positivity
  let V := (integerDot u u).natAbs
  have hV : (V:ℤ)=integerDot u u := Int.natAbs_of_nonneg (by linarith [integerDot_positive u hu])
  have hVpos : 1≤(V:ℤ) := by rw [hV]; exact integerDot_positive u hu
  let c := 1/(2*(((U*(V+1):ℕ):ℝ)+1)*(2*L)^2)
  refine ⟨c,by dsimp [c]; positivity,?_⟩
  intro p n hn x s hs
  let lo := x-(U*n) • u
  let N := U*(V+1)*n+1
  have hlo : integerDot u lo=integerDot u x-(U:ℤ)*n*V := by
    simp only [lo,map_sub]
    have hh := (integerDot u).map_nsmul (U*n) u
    rw [hh,nsmul_eq_mul,← hV]
    push_cast
    ring
  let cost := fun l => linearPotential p (q l)
  let C := ∑ l : A, |cost l|
  have hC : 0≤C := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hcost (l : A) : |cost l|≤C := Finset.single_le_sum
    (f := fun l => |cost l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
  let F : PayoffField (Site d) A Unit → ℝ := fun f => tree.total q (fun y l => f y l ()-cost l) n x
  have hF : Measurable F := tree.total_measurable q _ (by
    apply measurable_pi_iff.mpr; intro y
    apply measurable_pi_iff.mpr; intro l
    exact ((measurable_pi_apply ()).comp ((measurable_pi_apply l).comp (measurable_pi_apply y))).sub_const _) n x
  have hlocal : ∀ f f', (∀ y∈revealedLevels (integerDot u) lo N, f y=f' y) → F f=F f' := by
    intro f f' hh
    apply tree.total_height_local q _ _ (integerDot u) hU n x
    intro y hy l
    have hym : y∈revealedLevels (integerDot u) lo N := by
      change integerDot u lo≤ integerDot u y ∧ integerDot u y< integerDot u lo+N
      rw [hlo]
      have hprod : (U:ℤ)*n≤(U:ℤ)*n*V := by
        exact le_mul_of_one_le_right (by positivity) hVpos
      constructor
      · nlinarith [(abs_le.mp hy).1]
      · dsimp [N]
        push_cast
        nlinarith [(abs_le.mp hy).2]
    rw [hh y hym]
  have hbound : ∀ᵐ ω ∂μ, |F (g ω)|≤(M+C)*n := hb.mono fun ω hω =>
    tree.total_bound q _ (fun y l => (abs_sub _ _).trans (add_le_add (hω y l) (hcost l))) n x
  have hsep (k : ℕ) : SeparatedBy (fun y z => dist (embed y) (embed z)) ρ
      (revealedLevels (integerDot u) lo (k+1)) (futureLevels (integerDot u) lo k R) := by
    let r₀ := (R:ℝ)/H
    have hr₀ : ρ<r₀ := (lt_div_iff₀ hH).mpr (by linarith [hR])
    refine ⟨r₀,hr₀,?_⟩
    intro y hy z hz
    have hlev : (R:ℤ)≤ |integerDot u y-integerDot u z| := by
      dsimp [revealedLevels,futureLevels] at hy hz
      have hy' := hy.2
      rw [abs_of_nonpos (by omega)]
      omega
    have hlev' : (R:ℝ)≤ |((integerDot u y-integerDot u z:ℤ):ℝ)| := by exact_mod_cast hlev
    exact (div_le_iff₀ hH).mpr (by linarith [hlev'.trans (integerDot_dist u y z)])
  have hdel (k : ℕ) : ∀ᵐ ω ∂μ, |F (g ω)-F (deleteLevelBand (integerDot u) lo k R (g ω))|≤L := by
    let band := fun y => integerDot u lo+k≤ integerDot u y∧integerDot u y≤ integerDot u lo+k+R
    have hband : ∀ y z, band y → band z → linearPotential (embed u) y-linearPotential (embed u) z≤R := by
      intro y z hy hz
      rw [← integerDot_real,← integerDot_real]
      dsimp [band] at hy hz
      exact_mod_cast (show integerDot u y-integerDot u z≤(R:ℤ) by omega)
    have hv := tree.bandVisit_uniform q (linearPotential (embed u)) ht hr.le hr' hcontract band R hband n x
    filter_upwards [hb] with ω hω
    have hpay (y : Site d) (l : A) : |(g ω y l ()-cost l)-
        (deleteLevelBand (integerDot u) lo k R (g ω) y l ()-cost l)|≤ @ite ℝ (band y) (Classical.propDecidable _) M 0 := by
      by_cases hy : band y
      · have hy' : integerDot u lo+k≤ integerDot u y∧integerDot u y≤ integerDot u lo+k+R := hy
        simp [deleteLevelBand,hy,hy']
        exact hω y l
      · have hy' : ¬(integerDot u lo+k≤ integerDot u y∧integerDot u y≤ integerDot u lo+k+R) := hy
        simp [deleteLevelBand,hy,hy']
    exact (tree.total_difference_visit q _ _ band hM.le hpay n x).trans (mul_le_mul_of_nonneg_left hv hM.le)
  have hmgf := local_functional_mgf g hg (integerDot u) lo N R F hF hlocal
    (show 0≤(M+C)*n by positivity) hL hbound (fun k _ => hdep _ _ (hsep k)) (fun k _ => hdel k)
  have hN : 0<N := by dsimp [N]; omega
  have hv : 0< (⟨(N:ℝ)*(2*L)^2,by positivity⟩ : ℝ≥0) := by
    change 0<(N:ℝ)*(2*L)^2
    positivity
  apply (subGaussian_gaussian_tail hv hmgf hs).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  change -(s^2)/(2*((N:ℝ)*(2*L)^2))≤-c*s^2/n
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hden : (N:ℝ)≤(((U*(V+1):ℕ):ℝ)+1)*n := by dsimp [N]; push_cast; nlinarith
  dsimp [c]
  rw [show -(1/(2*(((U*(V+1):ℕ):ℝ)+1)*(2*L)^2))*s^2/n=
    -(s^2)/(2*(((U*(V+1):ℕ):ℝ)+1)*n*(2*L)^2) by field_simp]
  rw [neg_div,neg_div]
  apply neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) _)
  nlinarith [mul_le_mul_of_nonneg_right hden (sq_nonneg (2*L))]

end
end FiniteRange.Games
