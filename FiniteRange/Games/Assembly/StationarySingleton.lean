import FiniteRange.Games.SingletonReflect
import FiniteRange.Games.OnePlayerSpatialUniform
import FiniteRange.Games.CanonicalField

/-! O2. The stationary theorem at a fixed tilt, with no range assumption.
Retain the translate in the limit when removing the positivity shift. -/
open MeasureTheory Filter
namespace FiniteRange.Games
noncomputable section
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}

def StationaryPoint (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J) (ω : Ω)
    (rule : Rule) (p : Space d) (x : Site d) (h : ℝ) :=
  ∀ D : ℕ, ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ y : Site d,
    y-x∈moveGroup q → dist (embed y) (embed x)≤D*n →
    |(sampleGame q g ω p).average rule n y-h|≤ε

theorem stationary_max_point [Subsingleton J] (q : I → J → Site d)
    (g : Ω → PayoffField (Site d) I J) (j : J) (hmove : ∃ i, q i j≠0)
    {M : ℝ} (hM : 0≤M) (hg : Measurable g) (hs : Stationary μ g)
    (hb : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M) (p : Space d) (rule : Rule)
    (hX14 : X14Subadditive (μ.map (singletonPositiveField q g j M p)))
    (hX6 : X6Pointwise (μ.map (singletonPositiveField q g j M p))) :
    ∀ᵐ ω ∂μ, ∀ x, ∃ h, StationaryPoint q g ω rule p x h := by
  classical
  let C := singletonShift q j M p
  let F := singletonPositiveField q g j M p
  let f : SiteVector I J → SiteVector I Unit := fun a i _ => a i j-linearPotential p (q i j)+C
  have hf : Measurable f := measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun _ =>
    (((measurable_pi_apply j).comp (measurable_pi_apply i)).sub_const _).add_const _
  have hF : Measurable F := measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun i =>
    (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp ((measurable_pi_apply x).comp hg))).sub_const _).add_const _
  have hstat : Stationary μ (fun ω x i (_ : Unit) => F ω x i) := transformField_stationary f hf g hg hs
  have hC : 0<C := singletonShift_pos q j hM p
  letI : IsProbabilityMeasure (μ.map F) := Measure.isProbabilityMeasure_map hF.aemeasurable
  have hpay : ∀ᵐ w ∂(μ.map F), ∀ x i, 0≤w x i ∧ w x i≤2*C := by
    rw [ae_map_iff hF.aemeasurable (by simp only [Set.setOf_forall]; measurability)]
    exact hb.mono fun ω hω x i => singletonPositiveField_range q g j hM p ω hω x i
  obtain ⟨v,_,_,hv⟩ := onePlayer_uniform_proportional (μ.map F) (fun i => q i j)
    rule (show 0≤2*C by positivity) hpay hmove (canonical_scalar_shift_preserving F hF hstat)
    hX14 hX6
  have hgroup : moveGroup q=AddSubgroup.closure (Set.range fun i => q i j) := by
    unfold moveGroup
    congr 1
    ext y
    constructor
    · rintro ⟨⟨i,k⟩,rfl⟩
      obtain rfl := Subsingleton.elim k j
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨(i,j),rfl⟩
  filter_upwards [ae_of_ae_map hF.aemeasurable hv] with ω hω x
  refine ⟨v (shiftField x (F ω))-C,?_⟩
  intro D ε he
  obtain ⟨N,hN⟩ := hω x D ε he
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn' y hy hd
  rw [hgroup] at hy
  have h := hN n hn y hy hd
  let G := singlePlayerGame (fun i => q i j) (fun x i => g ω x i j-linearPotential p (q i j))
  let H := singlePlayerGame (fun i => q i j) (F ω)
  have ht := Game.average_add_payment G H C (fun _ _ _ => rfl) (fun _ _ _ => rfl) rule hn' y
  have ha := singleton_average q (fun x i j => g ω x i j-linearPotential p (q i j)) j rule n y
  change (sampleGame q g ω p).average rule n y=G.average rule n y at ha
  change |H.average rule n y-v (shiftField x (F ω))|≤ε at h
  rw [ha,show ∀ a b : ℝ, a-(b-C)=a+C-b from fun a b => by ring,← ht]
  exact h

theorem stationary_min_point [Subsingleton I] (q : I → J → Site d)
    (g : Ω → PayoffField (Site d) I J) (i : I) (hmove : ∃ j, q i j≠0)
    {M : ℝ} (hM : 0≤M) (hg : Measurable g) (hs : Stationary μ g)
    (hb : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M) (p : Space d) (rule : Rule)
    (hX14 : X14Subadditive (μ.map (singletonPositiveField (fun j i => q i j) (reflectedField g) i M (-p))))
    (hX6 : X6Pointwise (μ.map (singletonPositiveField (fun j i => q i j) (reflectedField g) i M (-p)))) :
    ∀ᵐ ω ∂μ, ∀ x, ∃ h, StationaryPoint q g ω rule p x h := by
  let f : SiteVector I J → SiteVector J I := fun a j i => -a i j
  have hf : Measurable f := measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun i =>
    (show Measurable (fun a : SiteVector I J => a i j) from (measurable_pi_apply j).comp (measurable_pi_apply i)).neg
  have hr : ∀ᵐ ω ∂μ, ∀ x j i, |reflectedField g ω x j i|≤M :=
    hb.mono fun ω h x j i => by simpa [reflectedField] using h x i j
  have hgroup : moveGroup (fun j i => q i j) = moveGroup q := by
    unfold moveGroup
    congr 1
    ext y
    constructor <;> rintro ⟨⟨a,b⟩,rfl⟩ <;> exact ⟨(b,a),rfl⟩
  have ht := stationary_max_point (fun j i => q i j) (reflectedField g) i hmove hM
    (transformField_measurable f hf g hg) (transformField_stationary f hf g hg hs)
    hr (-p) rule.reflect hX14 hX6
  filter_upwards [ht] with ω hω x
  obtain ⟨h,hh⟩ := hω x
  refine ⟨-h,?_⟩
  intro D ε he
  filter_upwards [hh D ε he] with n hn y hy hd
  rw [← hgroup] at hy
  have hu := hn y hy hd
  rw [sampleGame_reflected] at hu
  simp only [Game.average,Game.total,Game.evaluation_reflect,neg_div] at hu ⊢
  rw [show ∀ a : ℝ, a- -h= -(-a-h) from fun a => by ring,abs_neg]
  exact hu

end
end FiniteRange.Games
