import FiniteRange.Games.StableFormOrder
import FiniteRange.Games.RetainedOrder

/-! O4: on an escaping sequence with bounded symbol, a bounded residual
projection fixes the retained tree and its exact zero pure value.
Every discarded decision has arbitrarily large loss eventually. -/

open Filter Topology
open scoped Classical RealInnerProductSpace

namespace FiniteRange.Games

noncomputable section

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem escaping_tree_selection (tree : TurnTree A) (q : A→E) (p : ℕ→E)
    (hp : Tendsto (fun n => ‖p n‖) atTop atTop)
    {C : ℝ} (hσ : ∀ᶠ n in atTop, |tree.value (fun l => ⟪p n,q l⟫)|≤C) :
    ∃ φ : ℕ→ℕ, StrictMono φ ∧ ∃ r : ℕ→E, ∃ B : ℝ, ∃ u : E, ‖u‖=1 ∧
      tree.value (fun l => ⟪u,q l⟫)=0 ∧
      (∀ᶠ n in atTop, ‖r n‖≤B) ∧
      Tendsto (fun n => ‖p (φ n)-r n‖) atTop atTop ∧
      (∀ᶠ n in atTop,
        tree.value (fun l => ⟪p (φ n)-r n,q l⟫)=0 ∧
        tree.orderedRetained (fun l => ⟪p (φ n)-r n,q l⟫)=tree.orderedRetained (fun l => ⟪u,q l⟫)) ∧
      (∀ κ : ℝ, ∀ᶠ n in atTop, tree.separatedGaps (fun l => ⟪p (φ n)-r n,q l⟫) κ) := by
  classical
  let S := insert 0 (tree.subtreeForms q)
  obtain ⟨φ,hφ,r,B,hr,hw,horder,hgap,hzero⟩ := stable_form_order S p hp
  let w := fun n => p (φ n)-r n
  let σ := fun v : E => tree.value (fun l => ⟪v,q l⟫)
  let D := ∑ l : A, ‖q l‖
  have hD (l : A) : ‖q l‖≤D := Finset.single_le_sum (f := fun l => ‖q l‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
  have hD₀ : 0≤D := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hB : 0≤B := by obtain ⟨n,hn⟩ := hr.exists; exact (norm_nonneg _).trans hn
  have hb : ∀ᶠ n in atTop, |σ (w n)|≤C+B*D := by
    filter_upwards [hr,hφ.tendsto_atTop.eventually hσ] with n hn hσ'
    have hpoint (l : A) : |⟪p (φ n),q l⟫-⟪w n,q l⟫|≤B*D := by
      dsimp [w]
      rw [inner_sub_left,sub_sub_cancel]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hn (hD l) (norm_nonneg _) hB)
    let f := fun l => ⟪p (φ n),q l⟫
    let g := fun l => ⟪w n,q l⟫
    have h₁ := tree.value_difference_le_cooperate f g (fun _ => B*D) (fun l => (abs_le.mp (hpoint l)).2)
    have h₂ := tree.value_difference_le_cooperate g f (fun _ => B*D) (fun l => by linarith [(abs_le.mp (hpoint l)).1])
    rw [tree.cooperate_const] at h₁ h₂
    change σ (p (φ n))-σ (w n)≤B*D at h₁
    change σ (w n)-σ (p (φ n))≤B*D at h₂
    have hh : |σ (w n)-σ (p (φ n))|≤B*D := abs_le.mpr ⟨by linarith only [h₁],h₂⟩
    have h := abs_add_le (σ (w n)-σ (p (φ n))) (σ (p (φ n)))
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add hh hσ') |>.trans_eq (by ring)
  have hz : ∀ᶠ n in atTop, σ (w n)=0 := by
    filter_upwards [hb,hzero (C+B*D)] with n hbound hn
    let a := tree.selectedForm q (w n)
    have ha : a∈S := Finset.mem_insert_of_mem (tree.selectedForm_mem_subtree q (w n))
    have h0 : (0:E)∈S := Finset.mem_insert_self _ _
    have he : σ (w n)=⟪w n,a⟫ := tree.selectedForm_value q (w n)
    have hh := hn a ha 0 h0
    change |⟪w n,a-0⟫|≤C+B*D → ⟪w n,a-0⟫=0 at hh
    rw [sub_zero] at hh
    rw [he] at hbound ⊢
    exact hh hbound
  obtain ⟨n₀,⟨hz₀,hn₀⟩,horder₀⟩ := ((hz.and ((tendsto_atTop.mp hw 1).mono fun n hn => zero_lt_one.trans_le hn)).and horder).exists
  let s := ‖w n₀‖⁻¹
  have hs : 0<s := inv_pos.mpr hn₀
  let u := s • w n₀
  have hu : ‖u‖=1 := by
    dsimp [u,s]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn₀.le),inv_mul_cancel₀ hn₀.ne']
  have he : (fun l => ⟪u,q l⟫)=(fun l => s*⟪w n₀,q l⟫) := by
    funext l
    exact real_inner_smul_left _ _ _
  have hσu : σ u=0 := by
    unfold σ
    rw [he]
    have hh := tree.value_affine (fun l => ⟪w n₀,q l⟫) s 0 hs.le
    change tree.value (fun l => ⟪w n₀,q l⟫)=0 at hz₀
    simpa [hz₀] using hh
  have hret : tree.orderedRetained (fun l => ⟪u,q l⟫)=tree.orderedRetained (fun l => ⟪w n₀,q l⟫) := by
    rw [he]
    exact tree.orderedRetained_scale (fun l => ⟪w n₀,q l⟫) hs
  refine ⟨φ,hφ,r,B,u,hu,hσu,hr,hw,?_,?_⟩
  · filter_upwards [hz,horder₀] with n hn horder'
    refine ⟨hn,?_⟩
    rw [hret]
    symm
    exact tree.orderedRetained_form_order q (w n₀) (w n)
      (fun a ha b hb => horder' a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
  · intro κ
    filter_upwards [hgap κ] with n hn
    exact tree.separatedGaps_of_form_gaps q (w n) κ (fun a ha b hb => hn a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))

end
end FiniteRange.Games
