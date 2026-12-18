import FiniteRange.Games.Assembly.OrderedVertex
import FiniteRange.Games.Assembly.RadialVertex

/-! H9/H11: choose a single relative vertex and inner radius before the
large observation. For the radial alternative there is no shift; for
the ordered alternative every site in the inner ball lies in the cone. -/
namespace FiniteRange.Games
noncomputable section
variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

theorem boundary_vertex_choice (b : Module.Basis ι ℝ E) (radial : Prop)
    {A C δ : ℝ} (hA : 0≤A) (hC : 0≤C) (hδ : 0<δ) :
    ∃ v : E, ∃ a : ℝ, 0<a ∧
      ∀ (pos : X→E) (center : E) (W : X→ℝ) {s R e : ℝ},
        0<s → s≤R → e≤δ*s/8 →
        (∀ x, (radial ∨ ∀ i, 0≤b.coord i (pos x-center)) → ‖pos x-center‖≤R →
          W x≤e+C*‖pos x-center‖) →
        let vertex := center+s • v
        A*‖center-vertex‖≤δ*s/4 ∧
        ∀ x, ‖pos x-vertex‖<a*s → ‖pos x-center‖≤s ∧ W x<δ*s/4 := by
  classical
  by_cases hr : radial
  · obtain ⟨a,ha,hnear⟩ := radial_vertex_without_shift (E:=E) (X:=X) hC hδ
    refine ⟨0,a,ha,?_⟩
    intro pos center W s R e hs hR he hW
    simp only [smul_zero,add_zero,sub_self,norm_zero,mul_zero]
    exact ⟨by positivity,hnear pos center W hs hR he (fun x hx => hW x (Or.inl hr) hx)⟩
  · obtain ⟨v,a,ha,hnear⟩ := ordered_vertex_shift b hA hC hδ
    refine ⟨v,a,ha,?_⟩
    intro pos center W s R e hs hR he hW
    exact hnear pos center W hs hR he (fun x hx hr => hW x (Or.inr hx) hr)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem vertex_distance_bound {A δ s : ℝ} {center vertex origin : E}
    (hA : 1≤A) (hδ : δ≤1/8) (hs : 0≤s)
    (hshift : A*‖center-vertex‖≤δ*s/4) :
    ‖vertex-origin‖≤‖center-origin‖+s := by
  have h := mul_le_mul_of_nonneg_right hA (norm_nonneg (center-vertex))
  have hs' := mul_le_mul_of_nonneg_right hδ hs
  have hshift' : ‖vertex-center‖≤s := by
    rw [norm_sub_rev]
    linarith only [h,hshift,hs',hs]
  calc
    _ = ‖(vertex-center)+(center-origin)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by linarith only [hshift'])

end
end FiniteRange.Games
