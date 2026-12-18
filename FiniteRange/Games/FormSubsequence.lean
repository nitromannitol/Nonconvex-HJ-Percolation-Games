import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! O4: a finite list of scalar form differences has one subsequence
on which every difference is bounded or diverges to one signed infinity. -/

open Filter Topology

namespace FiniteRange.Games

noncomputable section

def BoundedOrDivergent (f : ℕ→ℝ) : Prop :=
  (∃ B : ℝ, ∀ᶠ n in atTop, |f n|≤B) ∨ Tendsto f atTop atTop ∨ Tendsto f atTop atBot

theorem unbounded_above_subsequence (f : ℕ→ℝ)
    (h : ¬∃ B : ℝ, ∀ᶠ n in atTop, f n≤B) :
    ∃ φ : ℕ→ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop atTop := by
  apply subseq_tendsto_of_neBot
  rw [inf_map_atTop_neBot_iff]
  intro S hS N
  obtain ⟨B,hB⟩ := mem_atTop_sets.mp hS
  by_contra! hn
  apply h
  refine ⟨B,eventually_atTop.mpr ⟨N,fun n hn' => ?_⟩⟩
  by_contra! hh
  exact hn n hn' (hB (f n) (show B≤f n by linarith))

theorem one_form_subsequence (f : ℕ→ℝ) : ∃ φ : ℕ→ℕ, StrictMono φ ∧ BoundedOrDivergent (f ∘ φ) := by
  by_cases h₁ : ∃ B : ℝ, ∀ᶠ n in atTop, f n≤B
  · by_cases h₂ : ∃ B : ℝ, ∀ᶠ n in atTop, -f n≤B
    · obtain ⟨B,hB⟩ := h₁
      obtain ⟨C,hC⟩ := h₂
      refine ⟨id,strictMono_id,Or.inl ⟨max B C,?_⟩⟩
      filter_upwards [hB,hC] with n hb hc
      change |f n|≤max B C
      exact abs_le.mpr ⟨by linarith only [hc,le_max_right B C],hb.trans (le_max_left _ _)⟩
    · obtain ⟨φ,hφ,ht⟩ := unbounded_above_subsequence (fun n => -f n) h₂
      refine ⟨φ,hφ,Or.inr (Or.inr ?_)⟩
      exact tendsto_neg_atTop_iff.mp ht
  · obtain ⟨φ,hφ,ht⟩ := unbounded_above_subsequence f h₁
    exact ⟨φ,hφ,Or.inr (Or.inl ht)⟩

theorem BoundedOrDivergent.comp {f : ℕ→ℝ} (h : BoundedOrDivergent f) {φ : ℕ→ℕ} (hφ : StrictMono φ) :
    BoundedOrDivergent (f ∘ φ) := by
  rcases h with ⟨B,hB⟩|h|h
  · exact Or.inl ⟨B,hφ.tendsto_atTop.eventually hB⟩
  · exact Or.inr (Or.inl (h.comp hφ.tendsto_atTop))
  · exact Or.inr (Or.inr (h.comp hφ.tendsto_atTop))

theorem finite_form_subsequence {K : Type*} [Fintype K] (F : K→ℕ→ℝ) :
    ∃ φ : ℕ→ℕ, StrictMono φ ∧ ∀ k, BoundedOrDivergent (F k ∘ φ) := by
  classical
  have h (s : Finset K) : ∃ φ : ℕ→ℕ, StrictMono φ ∧ ∀ k∈s, BoundedOrDivergent (F k ∘ φ) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,by simp⟩
    | @insert k s hk ih =>
      obtain ⟨ψ,hψ,h⟩ := ih
      obtain ⟨χ,hχ,hk'⟩ := one_form_subsequence (F k ∘ ψ)
      refine ⟨ψ ∘ χ,hψ.comp hχ,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj'
      · exact hk'
      · exact (h j hj').comp hχ
  obtain ⟨φ,hφ,h⟩ := h Finset.univ
  exact ⟨φ,hφ,fun k => h k (Finset.mem_univ _)⟩

end
end FiniteRange.Games
