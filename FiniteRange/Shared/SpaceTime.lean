import FiniteRange.Shared.Grid
import FiniteRange.Shared.Split
import FiniteRange.Shared.Later

/-! A unit mesh suffices on a growing spacetime slab. We round time down, so
only the forward-in-time estimate of HJ D8 is used. -/
open MeasureTheory Filter Real Set
namespace FiniteRange.Shared
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {l d : ℕ} {β ν : ℝ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem slab_card {r : ℝ} (hr : 1 ≤ r) (hβ : 0 ≤ β) (hν : 0 ≤ ν)
    (s : Finset V) (hs : (s.card : ℝ) ≤ (2*(β*r^ν)/1+1)^d) :
    ((Finset.range (⌊r⌋₊+1) ×ˢ s).card : ℝ) ≤
      (2 * (2*β+1)^d) * r^(1 + ν*d) := by
  have hr0 := zero_lt_one.trans_le hr
  have hν1 := one_le_rpow hr hν
  rw [Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ 2*r * ((2*β+1)*r^ν)^d := by
      apply mul_le_mul _ _ (Nat.cast_nonneg _) (by positivity)
      · linarith [Nat.floor_le hr0.le]
      · exact hs.trans (pow_le_pow_left₀ (by positivity) (by linarith) d)
    _ = _ := by
      rw [Real.rpow_add hr0, Real.rpow_one, Real.rpow_mul_natCast hr0.le, mul_pow]
      ring

theorem spacetime_later (hl : l ≠ 0) (hβ : 0 ≤ β) (hν : 0 ≤ ν)
    (E W : ℝ → V → Set Ω)
    (hf : LogTail l (fun t => μ.real (W t 0)))
    (hs : ∀ t > 0, ∀ x, μ.real (W t x) = μ.real (W t 0))
    (hnear : ∀ᶠ t : ℝ in atTop, ∀ u ∈ Icc t (2*t), ∀ x y : V,
      dist x y ≤ (d+1 : ℝ) → E u x ⊆ W ⌊u⌋₊ y) :
    LogTail l (fun t => μ.real {ω | ∃ u ≥ t, ∃ x : V, ‖x‖ ≤ β*u^ν ∧ ω ∈ E u x}) := by
  let f := fun t => μ.real (W t 0)
  let g := fun r : ℝ => sSup (f '' Ici ((1/4 : ℝ) * r ^ (1 : ℝ)))
  have hg : LogTail l g := hf.envelope.rescale (c := 1/4) (by norm_num) one_pos
  have hg0 (r : ℝ) : 0 ≤ g r := by
    let a := (1/4 : ℝ)*r^(1:ℝ)
    have hb : BddAbove (f '' Ici a) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨u,_,rfl⟩
      exact measureReal_le_one
    exact measureReal_nonneg.trans (le_csSup hb (mem_image_of_mem f self_mem_Ici))
  have hpoly := hg.polynomial hl hg0 (C := 2*(2*β+1)^d) (b := 1 + ν*d)
    (by positivity) (by positivity)
  have hscale := hpoly.rescale (c := 2) zero_lt_two (β := 1) one_pos
  simp only [Real.rpow_one] at hscale
  refine LogTail.later (E := fun u => {ω | ∃ x : V, ‖x‖ ≤ β*u^ν ∧ ω ∈ E u x}) hl ?_
  refine hscale.mono ?_
  filter_upwards [hnear,eventually_ge_atTop 4] with t hn ht
  let r := 2*t
  have hr : 1 ≤ r := by unfold r; linarith
  have ht0 : 0 < t := by linarith
  obtain ⟨s,_,hcard,hcov⟩ := euclidean_grid (d := d) {x | ‖x‖ ≤ β*r^ν}
    (R := β*r^ν) (by have : 0 < r := zero_lt_one.trans_le hr; positivity) one_pos
    (fun _ h => h)
  let I := Finset.range (⌊r⌋₊+1) ×ˢ s
  let B := fun a : ℕ × V => if r/4 ≤ (a.1 : ℝ) then W a.1 a.2 else ∅
  refine le_trans (cover_probability (E := B) I (p := g r) ?_ ?_)
    (mul_le_mul_of_nonneg_right (slab_card hr hβ hν s hcard) (hg0 r))
  · rintro ω ⟨u,hu,x,hx,hω⟩
    have hu0 := ht0.trans_le hu.1
    have hxr : ‖x‖ ≤ β*r^ν :=
      hx.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow hu0.le hu.2 hν) hβ)
    obtain ⟨y,hy,hxy⟩ := hcov x hxr
    have hfloor : r/4 ≤ (⌊u⌋₊ : ℝ) := by
      unfold r
      linarith [hu.1, Nat.lt_floor_add_one u]
    refine ⟨(⌊u⌋₊,y), Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.floor_mono hu.2)), hy⟩, ?_⟩
    simp only [B, if_pos hfloor]
    exact hn u hu x y (by simpa using hxy) hω
  · rintro ⟨n,y⟩ _
    simp only [B]
    split
    · rename_i ha
      rw [hs _ (by linarith : (0:ℝ) < n)]
      refine le_csSup ⟨1, ?_⟩ (mem_image_of_mem f ?_)
      · rintro _ ⟨u,_,rfl⟩
        exact measureReal_le_one
      · rw [mem_Ici,Real.rpow_one]
        linarith
    · simpa using hg0 r

end FiniteRange.Shared
