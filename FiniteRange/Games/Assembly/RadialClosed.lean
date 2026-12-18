import FiniteRange.Games.Assembly.RadialContact
import FiniteRange.Games.ContactClosed

/-! H11. Truncation preserves the radial one-turn inequalities.
Projection of the resulting closed set over a compact height box
makes the existence of a contact a closed event in the field. -/
open Set
namespace FiniteRange.Games
noncomputable section
variable {X I J : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem RadialContact.cap {G : Game X I J} {rule : Rule} {P W : X → ℝ} {y : X}
    {c R C e D : ℝ} (h : RadialContact G rule P W y c R C e) (hc : 0 ≤ C)
    (hj : ∀ x i j, dist (G.next x i j) x ≤ D) :
    RadialContact G rule P (fun z => min (W z) (max 0 (C*(R+e)))) y c R C e := by
  let B := max 0 (C*(R+e))
  have hb : 0 ≤ B := le_max_left _ _
  refine ⟨by rw [h.zero,min_eq_left hb],fun z => le_min (h.nonneg z) hb,
    fun x hx => (min_le_left _ _).trans (h.height x hx),?_⟩
  intro x hx
  have hw : W x ≤ B := (h.height x hx).trans
    ((mul_le_mul_of_nonneg_left (add_le_add_left hx _) hc).trans (le_max_right _ _))
  have hcmp := G.S_iterate_local_le rule hj (f:=fun z => P z + min (W z) B)
    (g:=fun z => P z+W z) 1 x (fun z _ => add_le_add_right (min_le_left _ _) _)
  simp only [Function.iterate_one] at hcmp
  rw [min_eq_left hw]
  exact hcmp.trans (h.drift x hx)

theorem radial_closed (next : X → I → J → X) (rule : Rule)
    (P : X → ℝ) (y : X) (c R C e : ℝ) {D : ℝ} (hc : 0 ≤ C)
    (hj : ∀ x i j, dist (next x i j) x ≤ D) :
    IsClosed {f : PayoffField X I J | ∃ W, RadialContact (Game.mk f next) rule P W y c R C e} := by
  let B := max 0 (C*(R+e))
  letI : CompactSpace (Icc (0:ℝ) B) := isCompact_iff_compactSpace.mp isCompact_Icc
  let Z := PayoffField X I J × (X → Icc (0:ℝ) B)
  let W := fun (z : Z) x => (z.2 x : ℝ)
  let G := fun (z : Z) => Game.mk z.1 next
  let S := {z : Z | RadialContact (G z) rule P (W z) y c R C e}
  have hw (x : X) : Continuous (fun z : Z => W z x) :=
    continuous_subtype_val.comp ((continuous_apply x).comp continuous_snd)
  have hg (x : X) (i : I) (j : J) : Continuous (fun z : Z => z.1 x i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp ((continuous_apply x).comp continuous_fst))
  have hS : IsClosed S := by
    let T := fun (x : X) (z : Z) => (G z).S rule (fun t => P t + W z t) x
    have ht (x : X) : Continuous (T x) := by
      simpa only [Function.iterate_one] using continuous_S_iterate next (fun z : Z => z.1)
        hg rule (fun z t => P t + W z t) (fun t => continuous_const.add (hw t)) 1 x
    have heq : S = {z : Z | W z y = 0} ∩ ⋂ x, ⋂ _ : dist x y ≤ R,
        {z | W z x ≤ C*(dist x y+e)} ∩ {z | T x z ≤ P x + W z x - c} := by
      ext z
      simp only [mem_inter_iff,mem_setOf_eq,mem_iInter]
      exact ⟨fun h => ⟨h.zero,fun x hx => ⟨h.height x hx,h.drift x hx⟩⟩,
        fun h => ⟨h.1,fun x => (z.2 x).property.1,fun x hx => (h.2 x hx).1,
          fun x hx => (h.2 x hx).2⟩⟩
    rw [heq]
    exact (isClosed_eq (hw y) continuous_const).inter (isClosed_iInter fun x =>
      isClosed_iInter fun _ => (isClosed_le (hw x) continuous_const).inter
        (isClosed_le (ht x) ((continuous_const.add (hw x)).sub continuous_const)))
  have heq : Prod.fst '' S =
      {f : PayoffField X I J | ∃ W, RadialContact (Game.mk f next) rule P W y c R C e} := by
    ext f
    constructor
    · rintro ⟨⟨f,w⟩,h,rfl⟩
      exact ⟨_,h⟩
    rintro ⟨w,h⟩
    let w' : X → Icc (0:ℝ) B := fun x =>
      ⟨min (w x) B,le_min (h.nonneg x) (le_max_left _ _),min_le_right _ _⟩
    exact ⟨(f,w'),h.cap hc hj,rfl⟩
  rw [← heq]
  exact isClosedMap_fst_of_compactSpace _ hS

end
end FiniteRange.Games
