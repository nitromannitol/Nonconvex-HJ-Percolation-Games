import FiniteRange.Games.FormProjectionSequence

/-! O4: the residual escaping sequence has a fixed weak order on all
form pairs, with divergent positive differences, and every bounded
selected form with zero among the listed forms must vanish. -/

open Filter Topology
open scoped RealInnerProductSpace Classical

namespace FiniteRange.Games

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem stable_form_order (S : Finset E) (p : ℕ→E) (hp : Tendsto (fun n => ‖p n‖) atTop atTop) :
    ∃ φ : ℕ→ℕ, StrictMono φ ∧ ∃ r : ℕ→E, ∃ B : ℝ,
      (∀ᶠ n in atTop, ‖r n‖≤B) ∧ Tendsto (fun n => ‖p (φ n)-r n‖) atTop atTop ∧
      (∀ᶠ n in atTop, ∀ᶠ m in atTop, ∀ a∈S, ∀ b∈S,
        (⟪p (φ n)-r n,a⟫≤⟪p (φ n)-r n,b⟫ ↔ ⟪p (φ m)-r m,a⟫≤⟪p (φ m)-r m,b⟫)) ∧
      (∀ κ : ℝ, ∀ᶠ n in atTop, ∀ a∈S, ∀ b∈S, 0<⟪p (φ n)-r n,a-b⟫ → κ≤⟪p (φ n)-r n,a-b⟫) ∧
      (∀ C : ℝ, ∀ᶠ n in atTop, ∀ a∈S, ∀ b∈S, |⟪p (φ n)-r n,a-b⟫|≤C → ⟪p (φ n)-r n,a-b⟫=0) := by
  classical
  let K := ↥S×↥S
  let v : K→E := fun k => k.1.val-k.2.val
  obtain ⟨φ,hφ,r,B,hr,htri⟩ := finite_form_projection_sequence v p
  let w := fun n => p (φ n)-r n
  have hw : Tendsto (fun n => ‖w n‖) atTop atTop := by
    apply tendsto_atTop.mpr
    intro C
    filter_upwards [hr,(tendsto_atTop.mp (hp.comp hφ.tendsto_atTop) (C+B))] with n hn hp'
    change C+B≤‖p (φ n)‖ at hp'
    have h := norm_sub_le (p (φ n)-r n) (-r n)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h
    linarith only [h,hn,hp']
  refine ⟨φ,hφ,r,B,hr,hw,?_,?_,?_⟩
  · have hsign (k : K) : ∃ s : Prop, ∀ᶠ n in atTop, (⟪w n,v k⟫≤0 ↔ s) := by
      rcases htri k with ⟨hz,_⟩|ht|ht
      · exact ⟨True,Eventually.of_forall fun n => by change (⟪p (φ n)-r n,v k⟫≤0 ↔ True); rw [hz n]; simp⟩
      · refine ⟨False,?_⟩
        filter_upwards [(tendsto_atTop.mp ht 1)] with n hn
        change 1≤⟪w n,v k⟫ at hn
        simp [not_le.mpr (zero_lt_one.trans_le hn)]
      · refine ⟨True,?_⟩
        filter_upwards [(tendsto_atBot.mp ht 0)] with n hn
        change ⟪w n,v k⟫≤0 at hn
        simp [hn]
    choose s hs using hsign
    have hAll : ∀ᶠ n in atTop, ∀ k : K, (⟪w n,v k⟫≤0 ↔ s k) := by
      have h : ∀ᶠ n in atTop, ∀ k∈(Finset.univ:Finset K), (⟪w n,v k⟫≤0 ↔ s k) := by
        rw [Filter.eventually_all_finset]
        intro k _; exact hs k
      exact h.mono fun n hn k => hn k (Finset.mem_univ _)
    filter_upwards [hAll] with n hn
    filter_upwards [hAll] with m hm a ha b hb
    let k : K := (⟨a,ha⟩,⟨b,hb⟩)
    have he : (⟪w n,v k⟫≤0 ↔ ⟪w m,v k⟫≤0) := (hn k).trans (hm k).symm
    dsimp [v,k,w] at he
    simpa only [inner_sub_right,sub_nonpos] using he
  · intro κ
    have hk (k : K) : ∀ᶠ n in atTop, 0<⟪w n,v k⟫ → κ≤⟪w n,v k⟫ := by
      rcases htri k with ⟨hz,_⟩|ht|ht
      · exact Eventually.of_forall fun n hp => by
          change 0<⟪p (φ n)-r n,v k⟫ at hp
          rw [hz n] at hp
          exact (lt_irrefl _ hp).elim
      · exact (tendsto_atTop.mp ht κ).mono fun n hn _ => hn
      · exact (tendsto_atBot.mp ht 0).mono fun n hn hp => (not_lt_of_ge hn hp).elim
    have h : ∀ᶠ n in atTop, ∀ k∈(Finset.univ:Finset K), 0<⟪w n,v k⟫ → κ≤⟪w n,v k⟫ := by
      rw [Filter.eventually_all_finset]
      intro k _; exact hk k
    exact h.mono fun n hn a ha b hb => hn (⟨a,ha⟩,⟨b,hb⟩) (Finset.mem_univ _)
  · intro C
    have hk (k : K) : ∀ᶠ n in atTop, |⟪w n,v k⟫|≤C → ⟪w n,v k⟫=0 := by
      rcases htri k with ⟨hz,_⟩|ht|ht
      · exact Eventually.of_forall fun n _ => hz n
      · filter_upwards [(tendsto_atTop.mp ht (C+1))] with n hn hC
        change C+1≤⟪w n,v k⟫ at hn
        linarith only [hn,(abs_le.mp hC).2]
      · filter_upwards [(tendsto_atBot.mp ht (-C-1))] with n hn hC
        change ⟪w n,v k⟫≤ -C-1 at hn
        linarith only [hn,(abs_le.mp hC).1]
    have h : ∀ᶠ n in atTop, ∀ k∈(Finset.univ:Finset K), |⟪w n,v k⟫|≤C → ⟪w n,v k⟫=0 := by
      rw [Filter.eventually_all_finset]
      intro k _; exact hk k
    exact h.mono fun n hn a ha b hb => hn (⟨a,ha⟩,⟨b,hb⟩) (Finset.mem_univ _)

end
end FiniteRange.Games
