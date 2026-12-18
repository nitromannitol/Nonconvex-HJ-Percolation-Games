import FiniteRange.Games.Affine
import Mathlib.Data.Int.Interval
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! L4–L6: the deterministic two-rate/two-age comparison on a line.
The order of the two infinite index limits matters. The separable sum
estimate below supplies precisely the needed interchange, using ordinary
real suprema of bounded tails. -/

open Filter

namespace FiniteRange.Games

noncomputable section

/-- Interchange the two eventual quantifiers for an additive expression,
at the cost of arbitrarily small positive slack. -/
theorem eventually_add_swap {a b : ℕ → ℝ} {C ε : ℝ} (hε : 0 < ε)
    (hbdd : BddAbove (Set.range a))
    (h : ∀ᶠ i in atTop, ∀ᶠ j in atTop, a i+b j ≤ C) :
    ∀ᶠ j in atTop, ∀ᶠ i in atTop, a i+b j ≤ C+ε := by
  obtain ⟨I,hI⟩ := eventually_atTop.mp h
  let A : Set ℝ := a '' Set.Ici I
  have hA : A.Nonempty := ⟨a I,I,by simp,rfl⟩
  have hAb : BddAbove A := hbdd.mono (Set.image_subset_range _ _)
  have hs : sSup A-ε < sSup A := by linarith
  obtain ⟨v,hv,hv'⟩ := exists_lt_of_lt_csSup hA hs
  obtain ⟨i,hi,rfl⟩ := hv
  filter_upwards [hI i hi] with j hj
  filter_upwards [eventually_ge_atTop I] with i' hi'
  have ha : a i' ≤ sSup A := le_csSup hAb ⟨i',hi',rfl⟩
  linarith

/-- A bounded function on an integer half-line has a penalized maximizer.
Both the left and right half-line applications below contain zero. -/
theorem penalized_max (F : ℤ → ℝ) (H : Set ℤ) (hzero : (0:ℤ) ∈ H)
    (hF0 : F 0=0) (B : ℝ) (hF : ∀ x, F x ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ H, 0 ≤ F z-ε*|((z:ℤ):ℝ)| ∧
      ∀ x ∈ H, F x-ε*|(x:ℝ)| ≤ F z-ε*|(z:ℝ)| := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (B/ε)
  let ball : Finset ℤ := (Finset.Icc (-(N:ℤ)) (N:ℤ)).filter (fun x => x ∈ H)
  have hmem : (0:ℤ) ∈ ball := by simp [ball,hzero]
  let f := fun x : ℤ => F x-ε*|(x:ℝ)|
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image ball f ⟨0,hmem⟩
  have hzH : z ∈ H := (Finset.mem_filter.mp hz).2
  have hnonneg : 0 ≤ f z := by simpa [f,hF0] using hmax 0 hmem
  refine ⟨z,hzH,hnonneg,?_⟩
  intro x hx
  by_cases hxball : x ∈ ball
  · exact hmax x hxball
  · have hbig : (N:ℝ) < |(x:ℝ)| := by
      by_contra! hle
      have hb := abs_le.mp hle
      apply hxball
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,hx⟩
      · exact_mod_cast hb.1
      · exact_mod_cast hb.2
    have hneg : f x < 0 := by
      have hB := (div_lt_iff₀ hε).mp hN
      dsimp [f]
      nlinarith [hF x,mul_lt_mul_of_pos_left hbig hε]
    exact hneg.le.trans hnonneg

variable {D : ℕ}

/-- Core L4 contradiction. The profiles P and Q may be discount resolvents
or horizon record maxima/minima. A local gain at sites where P>0>Q,
together with the opposite half-line bounds on their centered differences,
is incompatible with divergent positive and negative central heights. -/
theorem line_two_profile_contradiction (P Q : ℕ → ℤ → ℝ)
    (hP : Tendsto (fun i => P i 0) atTop atTop)
    (hQ : Tendsto (fun j => Q j 0) atTop atBot)
    (hPbounded : ∀ i, ∃ B : ℝ, ∀ x, |P i x| ≤ B)
    (hQbounded : ∀ j, ∃ B : ℝ, ∀ x, |Q j x| ≤ B)
    {ε gain : ℝ} (hε : 0 < ε) (hgain : 4*ε*D < gain)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hleft : ∀ (j : ℕ) (x : ℤ), x ≤ 0 → -C₀-ε*|(x:ℝ)| ≤ Q j x-Q j 0)
    (hright : ∀ h : ℕ, ∃ C ≥ 0, ∀ (i : ℕ) (x : ℤ), -(h:ℤ) ≤ x →
      P i x-P i 0 ≤ C+ε*|(x:ℝ)|)
    (hstep : ∀ i j x, 0 < P i x → Q j x < 0 → ∃ z : ℤ,
      |((z-x:ℤ):ℝ)| ≤ D ∧
      (P i x-P i 0)-(Q j x-Q j 0)+gain ≤ (P i z-P i 0)-(Q j z-Q j 0)) : False := by
  let F := fun i j x => (P i x-P i 0)-(Q j x-Q j 0)
  have hF0 i j : F i j 0=0 := by simp [F]
  have hFbdd i j : ∃ B : ℝ, ∀ x, F i j x ≤ B := by
    obtain ⟨B,hB⟩ := hPbounded i
    obtain ⟨C,hC⟩ := hQbounded j
    refine ⟨2*B+2*C,fun x => ?_⟩
    dsimp [F]
    linarith [(abs_le.mp (hB x)).2,(abs_le.mp (hB 0)).1,
      (abs_le.mp (hC x)).1,(abs_le.mp (hC 0)).2]
  obtain ⟨C,hC,hR⟩ := hright D
  have hleftmax (x : ℤ) (hx : x ≤ 0) :
      ∀ᶠ i in atTop, ∀ᶠ j in atTop, F i j x ≤ C+C₀+2*ε*D+2*ε*|(x:ℝ)| := by
    filter_upwards [tendsto_atTop.mp hP (C₀+1)] with i hi
    obtain ⟨B,hB⟩ := hPbounded i
    filter_upwards [tendsto_atBot.mp hQ (-(2*B+1))] with j hj
    obtain ⟨B',hB'⟩ := hFbdd i j
    obtain ⟨z,hz,hz0,hmax⟩ := penalized_max (F i j) {x | x≤0} (by simp) (hF0 i j) B' hB'
      (by positivity : 0 < 2*ε)
    have hzle : z≤0 := hz
    have hL := hleft j z hzle
    have hH : 0 < P i z := by
      dsimp [F] at hz0
      nlinarith [mul_nonneg hε.le (abs_nonneg (z:ℝ))]
    have hQ' : Q j z < 0 := by
      dsimp [F] at hz0
      linarith [(abs_le.mp (hB z)).2,(abs_le.mp (hB 0)).1,
        mul_nonneg hε.le (abs_nonneg (z:ℝ))]
    obtain ⟨v,hv,hstep'⟩ := hstep i j z hH hQ'
    have hnear : -(D:ℤ) < z := by
      by_contra! hfar
      have hvle : v≤0 := by
        have h := (abs_le.mp hv).2
        have hh : (z:ℝ) ≤ -(D:ℝ) := by exact_mod_cast hfar
        exact_mod_cast (show (v:ℝ) ≤ 0 by push_cast at h; linarith)
      have hmax' := hmax v hvle
      have habs : |(v:ℝ)|-|(z:ℝ)| ≤ D := by
        have ht := abs_sub_abs_le_abs_sub (v:ℝ) (z:ℝ)
        exact ht.trans (by exact_mod_cast hv)
      dsimp [F] at hmax' hstep'
      nlinarith [mul_le_mul_of_nonneg_left habs (show 0 ≤ 2*ε by positivity)]
    have hzabs : |(z:ℝ)| ≤ D := by
      apply abs_le.mpr
      exact ⟨by exact_mod_cast hnear.le,by exact_mod_cast hzle.trans (by positivity : 0≤(D:ℤ))⟩
    have hR' := hR i z hnear.le
    have hxmax := hmax x hx
    dsimp [F] at hxmax ⊢
    nlinarith [mul_le_mul_of_nonneg_left hzabs (show 0 ≤ 2*ε by positivity)]
  obtain ⟨h,hh⟩ := exists_nat_gt ((C+C₀+6*ε*D+ε)/(2*ε))
  have hbig : C+C₀+6*ε*D+ε < 2*ε*h := by
    simpa only [mul_comm (h:ℝ)] using (div_lt_iff₀ (by positivity : 0 < 2*ε)).mp hh
  have hD : D < h := by
    by_contra! hdh
    have hdh' : (h:ℝ) ≤ D := by exact_mod_cast hdh
    nlinarith [mul_nonneg hε.le (show 0 ≤ (D:ℝ) by positivity)]
  let interval : Finset ℤ := Finset.Icc (-(h:ℤ)) (-(h:ℤ)+(D:ℤ))
  have hupper (x : ℤ) (hx : x ∈ interval) :
      ∀ᶠ j in atTop, ∀ᶠ i in atTop, F i j x ≤ C+C₀+2*ε*D+2*ε*|(x:ℝ)|+ε := by
    have hx' := Finset.mem_Icc.mp hx
    have hx0 : x≤0 := by omega
    have hbdd : BddAbove (Set.range (fun i => P i x-P i 0)) := by
      obtain ⟨C',_,hc⟩ := hright h
      refine ⟨C'+ε*|(x:ℝ)|,?_⟩
      rintro v ⟨i,rfl⟩
      exact hc i x hx'.1
    have hh' := eventually_add_swap hε hbdd (b := fun j => -(Q j x-Q j 0))
      (by simpa only [F,sub_eq_add_neg] using hleftmax x hx0)
    simpa only [F,sub_eq_add_neg] using hh'
  have hunif : ∀ᶠ j in atTop, ∀ᶠ i in atTop, ∀ x ∈ interval,
      F i j x ≤ C+C₀+2*ε*D+2*ε*|(x:ℝ)|+ε := by
    have h := (eventually_all_finset interval).mpr hupper
    filter_upwards [h] with j hj
    exact (eventually_all_finset interval).mpr hj
  obtain ⟨C',hC',hR'⟩ := hright h
  have hfar : ∀ᶠ j in atTop, ∀ᶠ i in atTop, ∃ z ∈ interval, 4*ε*(h-D:ℤ) ≤ F i j z := by
    filter_upwards [tendsto_atBot.mp hQ (-(C'+1))] with j hj
    obtain ⟨B,hB⟩ := hQbounded j
    filter_upwards [tendsto_atTop.mp hP (2*B+1)] with i hi
    obtain ⟨B',hB'⟩ := hFbdd i j
    obtain ⟨z,hz,hz0,hmax⟩ := penalized_max (F i j) {x | -(h:ℤ)≤x}
      (by simp) (hF0 i j) B' hB' (by positivity : 0<4*ε)
    have hzge : -(h:ℤ)≤z := hz
    have hH := hR' i z hzge
    have hP' : 0 < P i z := by
      dsimp [F] at hz0
      linarith [(abs_le.mp (hB z)).1,(abs_le.mp (hB 0)).2,
        mul_nonneg hε.le (abs_nonneg (z:ℝ))]
    have hQ' : Q j z < 0 := by
      dsimp [F] at hz0
      nlinarith [mul_nonneg hε.le (abs_nonneg (z:ℝ))]
    obtain ⟨v,hv,hstep'⟩ := hstep i j z hP' hQ'
    have hnear : z < -(h:ℤ)+(D:ℤ) := by
      by_contra! hfar
      have hvge : -(h:ℤ)≤v := by
        have hd := (abs_le.mp hv).1
        have hh : -(h:ℝ)+D ≤ (z:ℝ) := by exact_mod_cast hfar
        exact_mod_cast (show -(h:ℝ) ≤ v by push_cast at hd; linarith)
      have hmax' := hmax v hvge
      have habs : |(v:ℝ)|-|(z:ℝ)| ≤ D :=
        (abs_sub_abs_le_abs_sub _ _).trans (by exact_mod_cast hv)
      dsimp [F] at hmax' hstep'
      nlinarith [mul_le_mul_of_nonneg_left habs (show 0 ≤ 4*ε by positivity)]
    have hzabs : (h:ℝ)-D ≤ |(z:ℝ)| := by
      have hz' : (z:ℝ) ≤ -(h:ℝ)+D := by exact_mod_cast hnear.le
      linarith [neg_le_abs (z:ℝ)]
    refine ⟨z,Finset.mem_Icc.mpr ⟨hzge,hnear.le⟩,?_⟩
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hzabs (show 0 ≤ 4*ε by positivity)]
  obtain ⟨j,hj⟩ := (hunif.and hfar).exists
  obtain ⟨i,hi,hz⟩ := (hj.1.and hj.2).exists
  obtain ⟨z,hzm,hz⟩ := hz
  have hupper' := hi z hzm
  have hzabs : |(z:ℝ)| ≤ h := by
    have hz' := Finset.mem_Icc.mp hzm
    apply abs_le.mpr
    exact ⟨by exact_mod_cast hz'.1,by exact_mod_cast (show z≤(h:ℤ) by omega)⟩
  push_cast at hz
  nlinarith [mul_le_mul_of_nonneg_left hzabs (show 0 ≤ 2*ε by positivity)]

end
end FiniteRange.Games
