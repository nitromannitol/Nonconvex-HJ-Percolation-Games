import FiniteRange.Games.Assembly.GapTransfer
import FiniteRange.Games.MeanComparison

/-! O4. Uniform pointwise tails control the thresholds even when
the spatial test ranges over an arbitrary subset of a growing ball. -/
open MeasureTheory Filter Real Set
namespace FiniteRange.Games
open FiniteRange.Shared
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}

def regionGap (μ : Measure Ω) [IsProbabilityMeasure μ] (r : TailKind) (B : ℕ → Set (Site d))
    (F : ℕ → Ω → Site d → ℝ) :=
  upper (r.horizons.good μ) (fun z => sSup (F z.1 z.2 '' B z.1)) -
    lower (r.horizons.good μ) (fun z => sInf (F z.1 z.2 '' B z.1))

theorem exponential_region_gap (r : TailKind) (B : ℕ → Set (Site d))
    (x : Site d) (D : ℕ) (hb : ∀ n, (B n).Nonempty)
    (hx : ∀ n, ∀ y ∈ B n, dist (embed y) (embed x) ≤ D*n)
    (F : ℕ → Ω → Site d → ℝ) {c C a ε : ℝ} (hc : 0<c) (hC : 0<C)
    (ht : ∀ᶠ n : ℕ in atTop, ∀ y, μ.real {ω | ε < |F n ω y-a|}≤C*exp (-c*n)) :
    regionGap μ r B F ≤ 2*ε := by
  have hgood : ∀ᶠ z in r.horizons.good μ, ∀ y ∈ B z.1, |F z.1 z.2 y-a| ≤ ε := by
    rw [r.horizons.eventually_iff μ (P:=fun n ω => ∀ y ∈ B n, |F n ω y-a| ≤ ε)]
    apply r.of_strong
    let f := fun n : ℕ => C*exp (-c*n)
    have hsmall := exponential_strong (f:=f) r.index hC hc (Eventually.of_forall fun _ => le_rfl)
    apply (TailKind.strong r.index).horizons.mono _
      (strong_polynomial hsmall (fun n => by dsimp [f]; positivity)
        (show 0 < (2*(D:ℝ)+1)^d by positivity) d)
    filter_upwards [ht,eventually_ge_atTop 1] with n hn hn'
    let S := (latticeBall_finite x (D*n)).toFinset
    have hcard : (S.card:ℝ) ≤ (2*(D:ℝ)+1)^d*n^d := by
      rw [← mul_pow]
      have h : (S.card:ℝ) ≤ (2*(D:ℝ)*n+1)^d := by
        have hm : S.card ≤ (2*D*n+1)^d := latticeBall_card_bound x D n
        exact_mod_cast hm
      apply h.trans
      apply pow_le_pow_left₀ (by positivity)
      have h1 : (1:ℝ)≤n := by exact_mod_cast hn'
      linarith only [h1]
    refine le_trans (cover_probability (E:=fun y => {ω | ε < |F n ω y-a|}) S ?_
      (fun y _ => hn y)) (mul_le_mul_of_nonneg_right hcard (by positivity))
    intro ω hω
    push Not at hω
    obtain ⟨y,hy,h⟩ := hω
    exact ⟨y,by simpa [S] using hx n y hy,h⟩
  have hboth : ∀ᶠ z in r.horizons.good μ,
      a-ε ≤ sInf (F z.1 z.2 '' B z.1) ∧
      sInf (F z.1 z.2 '' B z.1) ≤ sSup (F z.1 z.2 '' B z.1) ∧
      sSup (F z.1 z.2 '' B z.1) ≤ a+ε := by
    filter_upwards [hgood] with z hz
    have he := (hb z.1).image (F z.1 z.2)
    have hl : ∀ b ∈ F z.1 z.2 '' B z.1, a-ε ≤ b := by
      rintro _ ⟨y,hy,rfl⟩
      linarith only [(abs_le.mp (hz y hy)).1]
    have hu : ∀ b ∈ F z.1 z.2 '' B z.1, b ≤ a+ε := by
      rintro _ ⟨y,hy,rfl⟩
      linarith only [(abs_le.mp (hz y hy)).2]
    obtain ⟨b,hb'⟩ := he
    exact ⟨le_csInf ⟨b,hb'⟩ hl,(csInf_le ⟨_,hl⟩ hb').trans (le_csSup ⟨_,hu⟩ hb'),
      csSup_le ⟨b,hb'⟩ hu⟩
  have hi := hboth.mono fun _ h => h.2.2
  have lo := hboth.mono fun _ h => h.1
  have hu : TailBound (r.horizons.good μ) (fun z => sSup (F z.1 z.2 '' B z.1)) :=
    ⟨⟨_,hboth.mono fun _ h => h.1.trans h.2.1⟩,⟨_,hi⟩⟩
  have hl : TailBound (r.horizons.good μ) (fun z => sInf (F z.1 z.2 '' B z.1)) :=
    ⟨⟨_,lo⟩,⟨_,hboth.mono fun _ h => h.2.1.trans h.2.2⟩⟩
  exact (sub_le_sub (hu.upper_le hi) (hl.le_lower lo)).trans_eq (by ring)

end
end FiniteRange.Games
