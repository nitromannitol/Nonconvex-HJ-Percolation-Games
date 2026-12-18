import FiniteRange.Games.ContactLaw

/-! L8 one-turn ordered contact event. The ordered pairs may specify one
or both directions. Heights are tested on radius R+D and rewards on
radius R only. Capping heights at R preserves all inequalities; compact
projection gives the required event in the exact restriction sigma-field. -/
open Set MeasureTheory Metric
namespace FiniteRange.Games
noncomputable section

variable {I J Ω Z : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

namespace Game

def IsLineContact (G : Game ℤ I J) (rule : Rule) (D c R : ℝ) (y : ℤ)
    (ordered : ℤ → ℤ → Prop) (bound : ℤ → ℤ → ℝ) (W : ℤ → ℝ) : Prop :=
  W y=0 ∧ (∀ x, 0≤W x) ∧
  (∀ x z, dist x y≤R+D → dist z y≤R+D → ordered x z → W z-W x≤bound x z) ∧
  ∀ x, dist x y≤R → W x<R → G.S rule W x≤W x-c

theorem lineContact_restrict (G : Game ℤ I J) (rule : Rule) (D c : ℝ) {R R' : ℝ}
    (hR : R'≤R) (y : ℤ) (ordered : ℤ → ℤ → Prop) (bound : ℤ → ℤ → ℝ) (W : ℤ → ℝ)
    (h : G.IsLineContact rule D c R y ordered bound W) :
    G.IsLineContact rule D c R' y ordered bound W :=
  ⟨h.1,h.2.1,fun x z hx hz ho => h.2.2.1 x z (hx.trans (by linarith)) (hz.trans (by linarith)) ho,
    fun x hx hw => h.2.2.2 x (hx.trans hR) (hw.trans_le hR)⟩

/-- Capping by R preserves the ordered difference bound and the
strict-height contact test. It yields a compact domain of heights. -/
theorem lineContact_cap (G : Game ℤ I J) (rule : Rule) {D : ℝ}
    (hmove : ∀ x i j, dist (G.next x i j) x≤D) (c R : ℝ) (hR : 0≤R)
    (y : ℤ) (ordered : ℤ → ℤ → Prop) (bound : ℤ → ℤ → ℝ)
    (hb : ∀ x z, ordered x z → 0≤bound x z) (W : ℤ → ℝ)
    (h : G.IsLineContact rule D c R y ordered bound W) :
    G.IsLineContact rule D c R y ordered bound (fun z => min (W z) R) := by
  refine ⟨by simp [h.1,hR],fun x => le_min (h.2.1 x) hR,?_,?_⟩
  · intro x z hx hz ho
    change min (W z) R - min (W x) R ≤ bound x z
    have hh := h.2.2.1 x z hx hz ho
    by_cases hcap : R≤W x
    · rw [min_eq_right hcap]
      linarith [min_le_right (W z) R,hb x z ho]
    · rw [min_eq_left (le_of_not_ge hcap)]
      linarith [min_le_left (W z) R]
  intro x hx hw
  change min (W x) R < R at hw
  change G.S rule (fun z => min (W z) R) x ≤ min (W x) R - c
  have hlt : W x<R := by
    by_contra! hh
    rw [min_eq_right hh] at hw
    exact lt_irrefl _ hw
  have hcmp := G.S_iterate_local_le rule hmove (f := fun z => min (W z) R) (g := W) 1 x
    (fun z _ => min_le_left _ _)
  simp only [Function.iterate_one] at hcmp
  rw [min_eq_left hlt.le]
  exact hcmp.trans (h.2.2.2 x hx hlt)

/-- The exact one-turn event reads only rewards in the radius-R ball. -/
theorem lineContact_local (G H : Game ℤ I J) (rule : Rule) (D c R : ℝ) (y : ℤ)
    (ordered : ℤ → ℤ → Prop) (bound : ℤ → ℤ → ℝ)
    (hnext : ∀ x i j, G.next x i j=H.next x i j)
    (hpay : ∀ x, dist x y≤R → ∀ i j, G.reward x i j=H.reward x i j)
    (W : ℤ → ℝ) : G.IsLineContact rule D c R y ordered bound W ↔
      H.IsLineContact rule D c R y ordered bound W := by
  have he (x : ℤ) (hx : dist x y≤R) : G.S rule W x=H.S rule W x := by
    unfold S T bellman
    simp only [hpay x hx,hnext]
  constructor <;> intro h
  · exact ⟨h.1,h.2.1,h.2.2.1,fun x hx hw => by rw [← he x hx]; exact h.2.2.2 x hx hw⟩
  · exact ⟨h.1,h.2.1,h.2.2.1,fun x hx hw => by rw [he x hx]; exact h.2.2.2 x hx hw⟩

end Game

variable [TopologicalSpace Z]

/-- Closed compact-height witness relation. All conditions are finite
coordinate inequalities or closed implications W(x)<R ⇒ ... . -/
theorem lineContactWitness_closed (next : ℤ → I → J → ℤ)
    (pay : Z → PayoffField ℤ I J) (hpay : ∀ x i j, Continuous (fun z => pay z x i j))
    (rule : Rule) (D c R : ℝ) (y : ℤ) (ordered : ℤ → ℤ → Prop) (bound : ℤ → ℤ → ℝ) :
    IsClosed {ζ : Z × (ℤ → Icc (0:ℝ) R) |
      (Game.mk (pay ζ.1) next).IsLineContact rule D c R y ordered bound (fun x => ζ.2 x)} := by
  let W := fun (ζ : Z × (ℤ → Icc (0:ℝ) R)) x => ((ζ.2 x : Icc (0:ℝ) R):ℝ)
  let g := fun (ζ : Z × (ℤ → Icc (0:ℝ) R)) => pay ζ.1
  have hW (x : ℤ) : Continuous (fun ζ : Z × (ℤ → Icc (0:ℝ) R) => W ζ x) :=
    continuous_subtype_val.comp ((continuous_apply x).comp continuous_snd)
  have hg (x : ℤ) (i : I) (j : J) : Continuous (fun ζ : Z × (ℤ → Icc (0:ℝ) R) => g ζ x i j) :=
    (hpay x i j).comp continuous_fst
  let C₀ := {ζ | W ζ y=0}
  let C₁ (x z : ℤ) := {ζ | W ζ z-W ζ x≤bound x z}
  let C₂ (x : ℤ) := {ζ | W ζ x<R → (Game.mk (g ζ) next).S rule (W ζ) x≤W ζ x-c}
  have hC₀ : IsClosed C₀ := isClosed_eq (hW y) continuous_const
  have hC₁ (x z : ℤ) : IsClosed (C₁ x z) := isClosed_le ((hW z).sub (hW x)) continuous_const
  have hC₂ (x : ℤ) : IsClosed (C₂ x) := by
    let eval := fun ζ => (Game.mk (g ζ) next).S rule (W ζ) x
    have hEval : Continuous eval := by
      simpa only [Function.iterate_one] using continuous_S_iterate next g hg rule W hW 1 x
    have hEq : C₂ x={ζ | R≤W ζ x} ∪ {ζ | eval ζ≤W ζ x-c} := by
      ext ζ
      change (W ζ x<R → eval ζ≤W ζ x-c) ↔ R≤W ζ x ∨ eval ζ≤W ζ x-c
      by_cases h : W ζ x<R <;> simp [h,le_of_not_gt,not_le]
    rw [hEq]
    exact (isClosed_le continuous_const (hW x)).union (isClosed_le hEval ((hW x).sub continuous_const))
  have he : {ζ : Z × (ℤ → Icc (0:ℝ) R) |
      (Game.mk (pay ζ.1) next).IsLineContact rule D c R y ordered bound (fun x => ζ.2 x)} =
      C₀ ∩ ((⋂ x : ℤ, ⋂ z : ℤ, ⋂ _ : dist x y≤R+D, ⋂ _ : dist z y≤R+D,
        ⋂ _ : ordered x z, C₁ x z) ∩ (⋂ x : ℤ, ⋂ _ : dist x y≤R, C₂ x)) := by
    ext ζ
    simp only [Game.IsLineContact,C₀,C₁,C₂,W,g,mem_setOf_eq,mem_inter_iff,mem_iInter]
    have hn : ∀ x : ℤ, 0≤(ζ.2 x:ℝ) := fun x => (ζ.2 x).property.1
    aesop
  rw [he]
  exact hC₀.inter ((isClosed_iInter fun x => isClosed_iInter fun z => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => hC₁ x z).inter
    (isClosed_iInter fun x => isClosed_iInter fun _ => hC₂ x))

theorem lineContactAt_closed (next : ℤ → I → J → ℤ)
    (pay : Z → PayoffField ℤ I J) (hpay : ∀ x i j, Continuous (fun z => pay z x i j))
    (rule : Rule) {D : ℝ} (hmove : ∀ x i j, dist (next x i j) x≤D)
    (c R : ℝ) (hR : 0≤R) (y : ℤ) (ordered : ℤ → ℤ → Prop) (bound : ℤ → ℤ → ℝ)
    (hb : ∀ x z, ordered x z → 0≤bound x z) :
    IsClosed {ζ | ∃ W, (Game.mk (pay ζ) next).IsLineContact rule D c R y ordered bound W} := by
  letI : CompactSpace (Icc (0:ℝ) R) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc := lineContactWitness_closed next pay hpay rule D c R y ordered bound
  have hclosed := isClosedMap_fst_of_compactSpace _ hc
  have he : Prod.fst '' {ζ : Z × (ℤ → Icc (0:ℝ) R) |
      (Game.mk (pay ζ.1) next).IsLineContact rule D c R y ordered bound (fun x => ζ.2 x)} =
      {ζ | ∃ W, (Game.mk (pay ζ) next).IsLineContact rule D c R y ordered bound W} := by
    ext ζ
    simp only [mem_image,Prod.exists,mem_setOf_eq]
    constructor
    · rintro ⟨u,W,hW,rfl⟩
      exact ⟨fun x => W x,hW⟩
    · rintro ⟨W,hW⟩
      have hcap := (Game.mk (pay ζ) next).lineContact_cap rule hmove c R hR y ordered bound hb W hW
      let W' : ℤ → Icc (0:ℝ) R := fun z => ⟨min (W z) R,le_min (hW.2.1 z) hR,min_le_right _ _⟩
      exact ⟨ζ,W',hcap,rfl⟩
  rw [← he]
  exact hclosed

/-- Exact radius-R restriction measurability of the contact event. -/
theorem lineContact_measurable_restriction (next : ℤ → I → J → ℤ)
    (g : Ω → PayoffField ℤ I J) (rule : Rule) {D : ℝ}
    (hmove : ∀ x i j, dist (next x i j) x≤D) (c R : ℝ) (hR : 0≤R) (y : ℤ)
    (ordered : ℤ → ℤ → Prop) (bound : ℤ → ℤ → ℝ) (hb : ∀ x z, ordered x z → 0≤bound x z)
    (support : Finset ℤ) (hsupport : ∀ x, x∈support ↔ dist x y≤R) :
    MeasurableSet[restrictionSigma g (support : Set ℤ)]
      {ω | ∃ W, (Game.mk (g ω) next).IsLineContact rule D c R y ordered bound W} := by
  classical
  let E : Set (↥support → I → J → ℝ) := {f |
    ∃ W, (Game.mk (extendPayoff support f) next).IsLineContact rule D c R y ordered bound W}
  have hE : IsClosed E := lineContactAt_closed next (extendPayoff support)
    (extendPayoff_continuous support) rule hmove c R hR y ordered bound hb
  have he : {ω | ∃ W, (Game.mk (g ω) next).IsLineContact rule D c R y ordered bound W} =
      (fun ω (x : ↥support) => g ω x) ⁻¹' E := by
    ext ω
    apply exists_congr fun W => ?_
    exact (Game.mk (g ω) next).lineContact_local (Game.mk (extendPayoff support (fun x => g ω x)) next)
      rule D c R y ordered bound (fun _ _ _ => rfl) (fun x hx i j => by
        have hx' := (hsupport x).mpr hx
        change g ω x i j = extendPayoff support (fun y => g ω y) x i j
        simp [extendPayoff,hx']) W
  rw [he]
  exact restrictPayoff_measurable support g hE.measurableSet

end
end FiniteRange.Games
