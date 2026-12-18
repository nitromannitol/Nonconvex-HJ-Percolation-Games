import FiniteRange.Games.Assembly.GameConclusion

/-! G3 and G4. Join the two parity translates without changing
the deterministic limits. The radius on each translate absorbs
the fixed displacement of its origin. -/
open Filter Set
namespace FiniteRange.Games
open scoped LatticeDistance
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
  [Fintype J] [Nonempty J] (q : I → J → Site d)
  {g : Ω → PayoffField (Site d) I J} {rule : Rule} {v : moveSpan q → ℝ} {ω : Ω}

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem coset_distance (x y : Site d) {t A : ℝ} (ht : 1 ≤ t)
    (hx : dist (embed x) 0 ≤ A*t) (hxy : x-y ∈ moveGroup q) :
    dist (⟨x-y,hxy⟩ : moveGroup q) 0 ≤ (A+‖embed y‖)*t := by
  rw [moveGroup_ambient_dist,AddSubgroup.coe_zero,embed_zero,dist_zero_right]
  rw [dist_zero_right] at hx
  change ‖embed (x-y)‖ ≤ _
  rw [embed_sub,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hx (le_mul_of_one_le_right (norm_nonneg _) ht))

theorem two_cosets_uniform (a : Site d)
    (hcos : ∀ x, x∈moveGroup q ∨ x-a∈moveGroup q)
    (hw : CompactEvent q g rule v ω) (p : moveSpan q) (A : ℕ) {ε : ℝ} (he : 0 < ε) :
    (∀ᶠ n : ℕ in atTop, ∀ x : Site d, dist (embed x) 0≤A*n →
        |(sampleGame q g ω p.val).average rule n x-v p|<ε) ∧
    (∀ᶠ t : ℝ in atTop, ∀ x : Site d, dist (embed x) 0≤A*t →
        |(sampleGame q g ω p.val).discountValue rule (1/t) x-v p|<ε) := by
  let p' : ({p} : Set (moveSpan q)) := ⟨p,rfl⟩
  have hs (x : Site d) : ∃ y ∈ ({0,a} : Finset (Site d)), x-y ∈ moveGroup q := by
    rcases hcos x with h|h
    · exact ⟨0,by simp,by simpa using h⟩
    exact ⟨a,by simp,h⟩
  let B := fun y : Site d => (A:ℝ)+‖embed y‖
  have hb (y : Site d) : 0 ≤ B y := by dsimp [B]; positivity
  let F : Finset (Site d) := {0,a}
  constructor
  · have hh := (eventually_all_finset F).mpr (fun y _ =>
      (hw y {p} isCompact_singleton).1 (B y) (hb y) (ε/2) (half_pos he))
    filter_upwards [hh,eventually_ge_atTop 1] with n hn hn' x hx
    obtain ⟨y,hy,hxy⟩ := hs x
    have hi := hn y hy p' ⟨x-y,hxy⟩ (coset_distance q x y (by exact_mod_cast hn') hx hxy)
    rw [translateGame_average] at hi
    simpa only [p',add_sub_cancel] using hi.trans_lt (half_lt_self he)
  · have hh := (eventually_all_finset F).mpr (fun y _ =>
      (hw y {p} isCompact_singleton).2 (B y) (hb y) (ε/2) (half_pos he))
    filter_upwards [hh,eventually_ge_atTop 1] with t ht ht' x hx
    obtain ⟨y,hy,hxy⟩ := hs x
    have hi := ht y hy p' ⟨x-y,hxy⟩ (coset_distance q x y ht' hx hxy)
    rw [translateGame_discountValue] at hi
    simpa only [p',add_sub_cancel] using hi.trans_lt (half_lt_self he)

end
end FiniteRange.Games
