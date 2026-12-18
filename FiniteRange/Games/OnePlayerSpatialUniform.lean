import FiniteRange.Games.MoveCoefficients

/-! O2: the stationary nonergodic coefficient-box result gives uniform
proportional Euclidean-ball convergence on every actual move-lattice
translate, with a potentially random common limit on each translate. -/

open MeasureTheory Filter

namespace FiniteRange.Games

noncomputable section

variable {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A] {d : ℕ}

theorem onePlayer_uniform_proportional (μ : Measure (Site d → A → ℝ)) [IsProbabilityMeasure μ]
    (q : A → Site d) (rule : Rule) {B : ℝ} (hB : 0≤B)
    (hpay : ∀ᵐ g ∂μ, ∀ x i, 0≤g x i∧g x i≤B) (hmove : ∃ i, q i≠0)
    (hstat : ∀ z, MeasurePreserving (shiftField z) μ μ)
    (hX14 : X14Subadditive μ) (hX6 : X6Pointwise μ) :
    ∃ v : (Site d → A → ℝ) → ℝ, Measurable v∧
      (∀ᵐ g ∂μ, ∀ x : Site d, ∀ z∈AddSubgroup.closure (Set.range q),
        v (shiftField (x+z) g)=v (shiftField x g))∧
      (∀ᵐ g ∂μ, ∀ x : Site d, ∀ D : ℕ, ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ y : Site d,
        y-x∈AddSubgroup.closure (Set.range q) → dist (embed y) (embed x)≤D*n →
        |(singlePlayerGame q g).average rule n y-v (shiftField x g)|≤ε) := by
  classical
  obtain ⟨v,hv,hinv,hbox⟩ := onePlayer_uniform_generatorBoxes μ q rule hB hpay hmove hstat hX14 hX6
  have he (x z : Site d) (g : Site d → A → ℝ) : shiftField z (shiftField x g)=shiftField (x+z) g := by
    funext y i
    simp only [shiftField]
    rw [show y+z+x=y+(x+z) by abel]
  have hInv := ae_all_iff.mpr (fun x : Site d => (hstat x).quasiMeasurePreserving.ae hinv)
  have hBox := ae_all_iff.mpr (fun x : Site d => (hstat x).quasiMeasurePreserving.ae hbox)
  refine ⟨v,hv,?_,?_⟩
  · filter_upwards [hInv] with g hg x z hz
    simpa only [he] using hg x z hz
  · let Q := fun i (_ : Unit) => q i
    have hgroup : moveGroup Q=AddSubgroup.closure (Set.range q) := by
      unfold moveGroup
      congr 1
      ext x
      constructor
      · rintro ⟨⟨i,j⟩,rfl⟩
        exact ⟨i,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨(i,()),rfl⟩
    obtain ⟨H,hH,hcoeff⟩ := move_group_coefficient_bound Q
    filter_upwards [hBox] with g hg x D ε hε
    obtain ⟨K,hK⟩ := exists_nat_gt (H*D)
    obtain ⟨N,hN⟩ := hg x K ε hε
    refine ⟨N,?_⟩
    intro n hn y hy hdist
    let z : moveGroup Q := ⟨y-x,by rwa [hgroup]⟩
    obtain ⟨m,hm,hbound⟩ := hcoeff z
    let c := fun i : A => m (i,())
    have hcoe : ∑ i : A,c i • q i=y-x := by
      have he : (∑ a : A×Unit,m a • Q a.1 a.2)=∑ i : A,c i • q i := by
        rw [Fintype.sum_prod_type]
        simp [Q,c]
      rw [he] at hm
      exact hm.symm
    have hdist' : ‖embed z.val‖≤D*n := by
      change ‖embed (y-x)‖≤D*n
      rw [← show embed y-embed x=embed (y-x) from ((siteEmbedHom d).map_sub y x).symm,← dist_eq_norm]
      exact hdist
    have hc (i : A) : |c i|≤K*n := by
      have h := hbound (i,())
      have h' : |(c i:ℝ)|≤(K:ℝ)*n := by
        exact (h.trans (mul_le_mul_of_nonneg_left hdist' hH)).trans
          (by nlinarith [mul_le_mul_of_nonneg_right hK.le (Nat.cast_nonneg (α := ℝ) n)])
      exact_mod_cast h'
    have h := hN n hn c hc
    rw [hcoe] at h
    simpa only [Game.average,singlePlayer_total_shift,sub_add_cancel] using h

end
end FiniteRange.Games
