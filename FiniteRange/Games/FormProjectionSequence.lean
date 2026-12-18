import FiniteRange.Games.FormSubsequence
import FiniteRange.Games.TieProjection

/-! O4: classify a finite family of form differences along an escaping
sequence, and subtract a bounded projection so all bounded differences
vanish exactly. Every divergent difference keeps its signed limit. -/

open Filter Topology
open scoped RealInnerProductSpace Classical

namespace FiniteRange.Games

noncomputable section

variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [Fintype K]

theorem finite_form_projection_sequence (v : K→E) (p : ℕ→E) :
    ∃ φ : ℕ→ℕ, StrictMono φ ∧ ∃ r : ℕ→E, ∃ B : ℝ, (∀ᶠ n in atTop, ‖r n‖≤B) ∧
      ∀ k, ((∀ n, ⟪p (φ n)-r n,v k⟫=0) ∧ (∃ C : ℝ, ∀ᶠ n in atTop, |⟪p (φ n),v k⟫|≤C)) ∨
        Tendsto (fun n => ⟪p (φ n)-r n,v k⟫) atTop atTop ∨
        Tendsto (fun n => ⟪p (φ n)-r n,v k⟫) atTop atBot := by
  classical
  obtain ⟨φ,hφ,htri⟩ := finite_form_subsequence (fun k n => ⟪p n,v k⟫)
  let bounded (k : K) : Prop := ∃ C : ℝ, ∀ᶠ n in atTop, |⟪p (φ n),v k⟫|≤C
  by_cases hnon : Nonempty {k : K // bounded k}
  · let K' := {k : K // bounded k}
    letI : Nonempty K' := hnon
    letI : Fintype K' := Fintype.ofFinite K'
    let w : K'→E := fun k => v k.val
    let V := Submodule.span ℝ (Set.range w)
    let r : ℕ→E := fun n => (V.orthogonalProjectionOnto (p (φ n)):E)
    have hb (k : K') := k.property
    choose C hC using hb
    let B₀ := finiteMax C
    have hB₀ : ∀ᶠ n in atTop, ∀ k : K', |⟪p (φ n),w k⟫|≤B₀ := by
      have h : ∀ᶠ n in atTop, ∀ k∈(Finset.univ:Finset K'), |⟪p (φ n),v k.val⟫|≤C k := by
        rw [Filter.eventually_all_finset]
        intro k _
        exact hC k
      filter_upwards [h] with n hn k
      exact (hn k (Finset.mem_univ _)).trans (le_finiteMax C k)
    obtain ⟨B,hB,hproj⟩ := finite_inner_projection_bound w B₀
    have hr : ∀ᶠ n in atTop, ‖r n‖≤B := hB₀.mono fun n hn => hproj (p (φ n)) hn
    refine ⟨φ,hφ,r,B,hr,fun k => ?_⟩
    by_cases hk : bounded k
    · exact Or.inl ⟨fun n => finite_inner_projection_residual w (p (φ n)) ⟨k,hk⟩,hk⟩
    · have hd : ∀ᶠ n in atTop, |⟪p (φ n),v k⟫-⟪p (φ n)-r n,v k⟫|≤B*‖v k‖ :=
        hr.mono fun n hn => finite_inner_projection_difference w (p (φ n)) (v k) B hn
      rcases htri k with hb|ht|ht
      · exact (hk hb).elim
      · right; left
        apply tendsto_atTop.mpr
        intro c
        filter_upwards [hd,(tendsto_atTop.mp ht (c+B*‖v k‖))] with n hn ht
        change c+B*‖v k‖≤⟪p (φ n),v k⟫ at ht
        linarith only [ht,(abs_le.mp hn).2]
      · right; right
        apply tendsto_atBot.mpr
        intro c
        filter_upwards [hd,(tendsto_atBot.mp ht (c-B*‖v k‖))] with n hn ht
        change ⟪p (φ n),v k⟫≤c-B*‖v k‖ at ht
        linarith only [ht,(abs_le.mp hn).1]
  · refine ⟨φ,hφ,fun _ => 0,0,Eventually.of_forall fun n => by simp,fun k => ?_⟩
    have hk : ¬bounded k := fun h => hnon ⟨⟨k,h⟩⟩
    rcases htri k with hb|ht|ht
    · exact (hk hb).elim
    · exact Or.inr (Or.inl (by simpa [Function.comp_def] using ht))
    · exact Or.inr (Or.inr (by simpa [Function.comp_def] using ht))

end
end FiniteRange.Games
