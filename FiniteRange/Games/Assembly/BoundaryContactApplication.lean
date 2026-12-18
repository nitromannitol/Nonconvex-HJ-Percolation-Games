import FiniteRange.Games.Assembly.BoundaryHull
import FiniteRange.Games.Assembly.BoundaryRecord
import FiniteRange.Games.Assembly.LineContactIteration

/-! H9: the radial and genuine record alternatives both produce the
same finite-age local contact used by the hull and support comparisons. -/
open scoped RealInnerProductSpace
namespace FiniteRange.Games
noncomputable section
variable {E X I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [PseudoMetricSpace X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem radial_boundary_contact (G : Game X I J) (rule : Rule) (pos : X→E)
    (p : E) (z : X) (W : X→ℝ) {D c radius cutoff : ℝ}
    (hD : 0≤D) (_hcut : 0≤cutoff) (hfit : (1+D)*cutoff≤radius)
    (hmove : ∀ x i j, dist (G.next x i j) x≤D)
    (hW : W z=0) (hnonneg : ∀ x, 0≤W x)
    (hcontact : ∀ x, dist x z≤radius →
      G.S rule (fun y => ⟪p,pos y⟫+W y) x≤⟪p,pos x⟫+W x-c) :
    BoundaryContact G rule pos p z W c cutoff := by
  refine ⟨hW,hnonneg,fun x t hx _ _ ht => ?_⟩
  apply G.contact_iterate_ball rule hD hmove
  intro y hy
  apply hcontact
  have htri := dist_triangle y x z
  have hh := mul_le_mul_of_nonneg_left ht hD
  nlinarith only [htri,hy,hx,hh,hfit]

theorem record_boundary_contact (G : Game X I J) (rule : Rule) (pos : X→E)
    (p : E) (y z : X) (n : ℕ) {D c cutoff : ℝ}
    (hmove : ∀ x i j, dist (G.next x i j) x≤D)
    (hmax : ∀ x, (G.tilt (fun y => ⟪p,pos y⟫)).recordHeight rule D c n y x≤
      (G.tilt (fun y => ⟪p,pos y⟫)).recordHeight rule D c n y z)
    (hage : ∀ (x : X) (t : ℕ), 0<t → (t:ℝ)≤cutoff →
      (G.tilt (fun y => ⟪p,pos y⟫)).recordHeight rule D c n y z-
      (G.tilt (fun y => ⟪p,pos y⟫)).recordHeight rule D c n y x≤cutoff →
      t≤(G.tilt (fun y => ⟪p,pos y⟫)).recordAge rule D c n y x) :
    BoundaryContact G rule pos p z
      (fun x => (G.tilt (fun y => ⟪p,pos y⟫)).recordHeight rule D c n y z-
        (G.tilt (fun y => ⟪p,pos y⟫)).recordHeight rule D c n y x) c cutoff := by
  refine ⟨sub_self _,fun x => sub_nonneg.mpr (hmax x),fun x t _ hW ht hsize => ?_⟩
  exact G.record_dual_comparison rule (fun y => ⟪p,pos y⟫) hmove c n y z x ht
    (hage x t ht hsize hW)

end
end FiniteRange.Games
