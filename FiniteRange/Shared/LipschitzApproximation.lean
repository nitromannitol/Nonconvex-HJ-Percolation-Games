import FiniteRange.HJ.CauchyEvolution

/-! The Lipschitz approximation of an unbounded uniformly continuous datum
can be proved directly by taking its greatest minorant at a fixed slope.
This removes the need to invoke smoothing for this particular consequence. -/
open Set Metric
namespace FiniteRange.HJ
variable {d : ℕ} {g : Space d → ℝ} {ε : ℝ}

theorem linear_modulus (hg : UniformContinuous g) (he : 0 < ε) :
    ∃ L ≥ (0:ℝ), ∀ x y, |g x-g y| ≤ ε + L*‖x-y‖ := by
  obtain ⟨δ,hδ,hs⟩ := Metric.uniformContinuous_iff.mp hg ε he
  let r := δ/2
  have hr : 0 < r := half_pos hδ
  have hrδ : r < δ := half_lt_self hδ
  let L := ε/r
  have hL := div_pos he hr
  have hstep (x y : Space d) (h : ‖x-y‖ ≤ r) : |g x-g y| ≤ ε := by
    rw [← dist_eq_norm] at h
    rw [← Real.dist_eq]
    exact (hs (h.trans_lt hrδ)).le
  have hh (n : ℕ) (x y : Space d) (h : ‖x-y‖ ≤ (n:ℝ)*r) :
      |g x-g y| ≤ ε + L*‖x-y‖ := by
    induction n generalizing x y with
    | zero =>
      have heq : x = y := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using h))
      simpa [heq] using he.le
    | succ n ih =>
      rcases le_or_gt ‖x-y‖ r with hnear | hfar
      · exact (hstep x y hnear).trans (le_add_of_nonneg_right
          (mul_nonneg hL.le (norm_nonneg _)))
      have hpos := hr.trans hfar
      let z := y + (r/‖x-y‖) • (x-y)
      have hz : ‖z-y‖ = r := by
        unfold z
        rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hpos.ne']
      have hx : ‖x-z‖ = ‖x-y‖-r := by
        rw [show x-z = (1-r/‖x-y‖) • (x-y) by unfold z; rw [sub_smul,one_smul]; abel,
          norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hpos).mpr hfar.le)),
          sub_mul,one_mul,div_mul_cancel₀ _ hpos.ne']
      have hi := ih x z (by rw [Nat.cast_succ] at h; linarith)
      rw [hx,mul_sub,show L*r = ε from div_mul_cancel₀ _ hr.ne'] at hi
      linarith [abs_sub_le (g x) (g z) (g y),hstep z y hz.le]
  refine ⟨L,hL.le,?_⟩
  intro x y
  obtain ⟨n,hn⟩ := exists_nat_gt (‖x-y‖/r)
  exact hh n x y ((div_le_iff₀ hr).mp hn.le)

theorem lipschitz_approximation (d : ℕ) : ApproximationX9 d := by
  intro f hf ε he
  obtain ⟨L,hL,hb⟩ := linear_modulus hf he
  let v := fun x y => f y+L*‖x-y‖
  let u := fun x => sInf (range (v x))
  have hlow (x) : ∀ a ∈ range (v x), f x-ε ≤ a := by
    rintro _ ⟨y,rfl⟩
    unfold v
    linarith [(abs_le.mp (hb x y)).2]
  have hup (x y) : u x ≤ v x y :=
    csInf_le ⟨_,hlow x⟩ (mem_range_self _)
  have hdiff (x y) : u x-u y ≤ L*‖x-y‖ := by
    rw [sub_le_comm]
    apply le_csInf (range_nonempty _)
    rintro _ ⟨z,rfl⟩
    have hh := hup x z
    unfold v at hh ⊢
    have hd := dist_triangle x y z
    simp only [dist_eq_norm] at hd
    linarith [mul_le_mul_of_nonneg_left hd hL]
  refine ⟨u,L,hL,?_,?_⟩
  · intro x y
    have hh := hdiff y x
    rw [norm_sub_rev] at hh
    exact abs_le.mpr ⟨by linarith,hdiff x y⟩
  intro x
  have hh : f x-ε ≤ u x := le_csInf (range_nonempty _) (hlow x)
  have hu : u x ≤ f x := by simpa [v] using hup x x
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end FiniteRange.HJ
