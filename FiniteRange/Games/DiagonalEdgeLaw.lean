import FiniteRange.Games.BernoulliBenchmark
import FiniteRange.Games.Tilt

/-! G4: independent undirected diagonal edge labels. Each edge is indexed
by its lower endpoint and the horizontal sign when traversed upwards.
The two parity classes use disjoint independent coordinates. -/

open MeasureTheory ProbabilityTheory

namespace FiniteRange.Games

noncomputable section

abbrev DiagonalEdge := Site 2 × Bool
abbrev EdgeLabels := DiagonalEdge → ℝ

/-- The order of actions in the matrix is Max-horizontal, Min-vertical.
The minFirst rule is therefore the announcement convention in G4. -/
def edgeMoves (i j : Bool) : Site 2 := separatedMoves horizontalStep verticalStep i j

def diagonalEdgeIndex (x : Site 2) (i j : Bool) : DiagonalEdge :=
  if j then (x,i) else (x+edgeMoves i j,!i)

theorem diagonalEdge_reverse (x : Site 2) (i j : Bool) :
    diagonalEdgeIndex (x+edgeMoves i j) (!i) (!j)=diagonalEdgeIndex x i j := by
  cases i <;> cases j <;> simp [diagonalEdgeIndex,edgeMoves,separatedMoves,signed] <;> abel

theorem edgeMove_length (i j : Bool) : ‖embed (edgeMoves i j)‖=Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _),EuclideanSpace.norm_sq_eq]
  congr 1
  cases i <;> cases j <;> norm_num [edgeMoves,separatedMoves,signed,horizontalStep,verticalStep,embed,Fin.sum_univ_two]

/-- An edge coordinate can be shared by two departure sites only when
those sites coincide or are endpoints of the same diagonal edge. -/
theorem diagonalEdge_shared_dist (x y : Site 2) (i j i' j' : Bool)
    (h : diagonalEdgeIndex x i j=diagonalEdgeIndex y i' j') :
    dist (embed x) (embed y)≤Real.sqrt 2 := by
  cases j <;> cases j'
  · have hu := congrArg Prod.snd h
    simp [diagonalEdgeIndex] at hu
    subst i'
    have he := congrArg Prod.fst h
    simp [diagonalEdgeIndex] at he
    subst y
    simp
  · have he := congrArg Prod.fst h
    change x+edgeMoves i false=y at he
    rw [← he,dist_comm,move_length,edgeMove_length]
  · have he := congrArg Prod.fst h
    change x=y+edgeMoves i' false at he
    rw [he,move_length,edgeMove_length]
  · have he := congrArg Prod.fst h
    change x=y at he
    subst y
    simp

def edgeLabelLaw : Measure EdgeLabels := uniformLabels DiagonalEdge

instance edgeLabelLaw_probability : IsProbabilityMeasure edgeLabelLaw := by
  unfold edgeLabelLaw
  infer_instance

def edgeDensityField (θ : ℝ) (ω : EdgeLabels) : PayoffField (Site 2) Bool Bool :=
  fun x i j => if ω (diagonalEdgeIndex x i j)≤θ then 1 else 0

theorem edgeDensity_measurable (θ : ℝ) : Measurable (edgeDensityField θ) := by
  apply measurable_pi_iff.mpr
  intro x
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  exact (measurable_const.ite measurableSet_Iic measurable_const).comp (measurable_pi_apply _)

/-- The field reads a shifted array of the very same edge labels under
translation, and the product law is invariant under reindexing. -/
theorem edgeDensity_stationary (θ : ℝ) : Stationary edgeLabelLaw (edgeDensityField θ) := by
  intro z
  let shift := fun (a : DiagonalEdge) => (a.1+z,a.2)
  have hshift : Function.Injective shift := by
    intro a b h
    apply Prod.ext
    · exact add_right_cancel (congrArg Prod.fst h)
    · have hh := congrArg Prod.snd h
      exact hh
  have hi : iIndepFun (fun a (ω : EdgeLabels) => ω a) edgeLabelLaw :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hm (a : DiagonalEdge) : Measurable (fun ω : EdgeLabels => ω a) := measurable_pi_apply a
  have h₁ := (hi.precomp hshift).map_fun_eq_infinitePi_map (fun a => hm (shift a))
  have h₂ := hi.map_fun_eq_infinitePi_map hm
  have he : edgeLabelLaw.map (fun ω a => ω (shift a)) = edgeLabelLaw := by
    rw [h₁]
    change Measure.infinitePi (fun a => edgeLabelLaw.map (fun ω => ω (shift a)))=edgeLabelLaw
    have hmap (a : DiagonalEdge) : edgeLabelLaw.map (fun ω => ω a)=unitUniform :=
      Measure.infinitePi_map_eval (fun _ : DiagonalEdge => unitUniform) a
    simp_rw [hmap]
    rfl
  have hshiftm : Measurable (fun ω : EdgeLabels => fun a => ω (shift a)) := measurable_pi_iff.mpr (fun a => hm (shift a))
  have htr : (fun ω x => edgeDensityField θ ω (x+z)) = edgeDensityField θ ∘ (fun ω a => ω (shift a)) := by
    funext ω x i j
    have he : diagonalEdgeIndex (x+z) i j=shift (diagonalEdgeIndex x i j) := by
      cases j
      · change (x+z+edgeMoves i false,!i)=(x+edgeMoves i false+z,!i)
        congr 1
        abel
      · rfl
    simp [edgeDensityField,he,Function.comp_def]
  rw [htr,← Measure.map_map (edgeDensity_measurable θ) hshiftm,he]

def incidentEdges (S : Set (Site 2)) : Set DiagonalEdge :=
  {a | ∃ x∈S, ∃ i j, diagonalEdgeIndex x i j=a}

theorem edgeDensity_sigma_le (θ : ℝ) (S : Set (Site 2)) :
    restrictionSigma (edgeDensityField θ) S ≤
      ⨆ a ∈ incidentEdges S, MeasurableSpace.comap (fun ω : EdgeLabels => ω a) inferInstance := by
  apply iSup_le
  intro x
  apply measurable_iff_comap_le.mp
  apply (@measurable_pi_iff _ _ _ (⨆ a ∈ incidentEdges S,
    MeasurableSpace.comap (fun ω : EdgeLabels => ω a) inferInstance) _ _).mpr
  intro i
  apply (@measurable_pi_iff _ _ _ (⨆ a ∈ incidentEdges S,
    MeasurableSpace.comap (fun ω : EdgeLabels => ω a) inferInstance) _ _).mpr
  intro j
  have hm : Measurable[⨆ a ∈ incidentEdges S, MeasurableSpace.comap (fun ω : EdgeLabels => ω a) inferInstance]
      (fun ω : EdgeLabels => ω (diagonalEdgeIndex x i j)) :=
    measurable_iff_comap_le.mpr (le_iSup_of_le (diagonalEdgeIndex x i j)
      (le_iSup_of_le ⟨x,x.property,i,j,rfl⟩ le_rfl))
  exact (measurable_const.ite measurableSet_Iic measurable_const).comp hm

theorem edgeDensity_range (θ : ℝ) (S T : Set (Site 2))
    (hsep : SeparatedBy (fun x y => dist (embed x) (embed y)) (Real.sqrt 2) S T) :
    Indep (restrictionSigma (edgeDensityField θ) S) (restrictionSigma (edgeDensityField θ) T) edgeLabelLaw := by
  have hdis : Disjoint (incidentEdges S) (incidentEdges T) := by
    apply Set.disjoint_left.mpr
    rintro a ⟨x,hx,i,j,hi⟩ ⟨y,hy,i',j',hj⟩
    obtain ⟨r,hr,h⟩ := hsep
    have h₁ := h x hx y hy
    have h₂ := diagonalEdge_shared_dist x y i j i' j' (hi.trans hj.symm)
    linarith
  have hi : iIndepFun (fun a (ω : EdgeLabels) => ω a) edgeLabelLaw :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hind := indep_iSup_of_disjoint (m := fun a : DiagonalEdge => MeasurableSpace.comap (fun ω : EdgeLabels => ω a) inferInstance)
    (fun a => (measurable_pi_apply a).comap_le) ((iIndepFun_iff_iIndep _ _ _).mp hi) hdis
  exact indep_of_indep_of_le hind (edgeDensity_sigma_le θ S) (edgeDensity_sigma_le θ T)

theorem edgeDensity_standing (θ : ℝ) : StandingHypotheses edgeLabelLaw (edgeDensityField θ) 1 := by
  refine ⟨by norm_num,edgeDensity_measurable θ,Filter.Eventually.of_forall ?_,edgeDensity_stationary θ,
    ⟨Real.sqrt 2,Real.sqrt_nonneg _,edgeDensity_range θ⟩⟩
  intro ω x i j
  simp only [edgeDensityField]
  split <;> norm_num

/-- The diagonal graph has two disjoint parity classes. Each incident
undirected edge lies entirely within the class of its departure site. -/
def siteParity (x : Site 2) : ℤ := (x 0+x 1)%2

theorem diagonalEdge_parity (x : Site 2) (i j : Bool) :
    siteParity (diagonalEdgeIndex x i j).1=siteParity x := by
  cases i <;> cases j <;> norm_num [siteParity,diagonalEdgeIndex,edgeMoves,separatedMoves,signed,
    horizontalStep,verticalStep,Pi.add_apply,Pi.neg_apply] <;> omega

theorem edgeDensity_independent_parities (θ : ℝ) :
    Indep (restrictionSigma (edgeDensityField θ) {x | siteParity x=0})
      (restrictionSigma (edgeDensityField θ) {x | siteParity x=1}) edgeLabelLaw := by
  let S : Set (Site 2) := {x | siteParity x=0}
  let T : Set (Site 2) := {x | siteParity x=1}
  have hdis : Disjoint (incidentEdges S) (incidentEdges T) := by
    apply Set.disjoint_left.mpr
    rintro a ⟨x,hx,i,j,hi⟩ ⟨y,hy,i',j',hj⟩
    have h₁ := diagonalEdge_parity x i j
    have h₂ := diagonalEdge_parity y i' j'
    rw [hi] at h₁
    rw [hj] at h₂
    change siteParity x=0 at hx
    change siteParity y=1 at hy
    omega
  have hi : iIndepFun (fun a (ω : EdgeLabels) => ω a) edgeLabelLaw :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hind := indep_iSup_of_disjoint (m := fun a : DiagonalEdge => MeasurableSpace.comap (fun ω : EdgeLabels => ω a) inferInstance)
    (fun a => (measurable_pi_apply a).comap_le) ((iIndepFun_iff_iIndep _ _ _).mp hi) hdis
  exact indep_of_indep_of_le hind (edgeDensity_sigma_le θ S) (edgeDensity_sigma_le θ T)

end
end FiniteRange.Games
