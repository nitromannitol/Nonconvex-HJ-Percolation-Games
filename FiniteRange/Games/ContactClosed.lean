import FiniteRange.Games.Locality
import FiniteRange.Games.Continuity
import FiniteRange.Games.RandomField
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! H4: the strict height cutoff makes the local contact conditions closed;
the capped heights lie in a compact product of intervals. Projection gives
measurability from the doubled-radius site vectors. -/

open Set MeasureTheory Filter Topology

namespace FiniteRange.Games

noncomputable section

variable {X I J Z : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem continuous_matrixValue [TopologicalSpace Z] (rule : Rule)
    {f : Z → I → J → ℝ} (hf : ∀ i j, Continuous (fun z => f z i j)) :
    Continuous (fun z => matrixValue rule (f z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact tendsto_matrixValue rule (fun i j => (hf i j).continuousAt)

theorem continuous_bellman_iterate [TopologicalSpace Z] (next : X → I → J → X)
    (g : Z → PayoffField X I J) (hg : ∀ x i j, Continuous (fun z => g z x i j))
    (rule : Rule) (a b : ℝ) (f : Z → X → ℝ) (hf : ∀ x, Continuous (fun z => f z x))
    (n : ℕ) (x : X) :
    Continuous (fun z => ((Game.mk (g z) next).bellman rule a b)^[n] (f z) x) := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih =>
    simp only [Function.iterate_succ_apply',Game.bellman]
    apply continuous_matrixValue
    intro i j
    exact (continuous_const.mul (hg x i j)).add (continuous_const.mul (ih (next x i j)))

theorem continuous_S_iterate [TopologicalSpace Z] (next : X → I → J → X)
    (g : Z → PayoffField X I J) (hg : ∀ x i j, Continuous (fun z => g z x i j))
    (rule : Rule) (f : Z → X → ℝ) (hf : ∀ x, Continuous (fun z => f z x))
    (n : ℕ) (x : X) :
    Continuous (fun z => ((Game.mk (g z) next).S rule)^[n] (f z) x) := by
  simp only [Game.S_apply_iterate,Game.T]
  exact (continuous_bellman_iterate next g hg rule 1 1 (fun z x => -f z x)
    (fun x => (hf x).neg) n x).neg

namespace Game

variable [PseudoMetricSpace X] (G : Game X I J)

/-- Every witness can be replaced by one lying globally in the given
compact height interval, by capping on the ball and setting zero outside.
The hypotheses are precisely the bounds on the affine cone lower bound. -/
theorem contact_bounded_witness (rule : Rule) {D : ℝ} (hD₀ : 0 ≤ D)
    (hD : ∀ x i j, dist (G.next x i j) x ≤ D)
    (p q : X → ℝ) (v c R lower : ℝ) (hR : 0 ≤ R) (hlower : lower ≤ 0)
    (y : X) (hcone : ∀ z, dist z y ≤ R →
      lower ≤ q z-p z-(q y-p y)-v*dist z y ∧ q z-p z-(q y-p y)-v*dist z y ≤ R) :
    (∃ W, G.IsContact rule D p q v c R y W) ↔
      (∃ W : X → Icc lower R, G.IsContact rule D p q v c R y (fun z => W z)) := by
  constructor
  · rintro ⟨W,hW⟩
    have hc := G.contact_cap rule hD p q v c R y W hR (fun z hz => (hcone z hz).2) hW
    let w : X → ℝ := fun z => if dist z y ≤ R then min (W z) R else 0
    have hw (z : X) : lower ≤ w z ∧ w z ≤ R := by
      by_cases hz : dist z y ≤ R
      · rw [show w z = min (W z) R from if_pos hz]
        exact ⟨le_min ((hcone z hz).1.trans (hW.2.1 z hz)) (hlower.trans hR),min_le_right _ _⟩
      · rw [show w z = 0 from if_neg hz]
        exact ⟨hlower,hR⟩
    let W' : X → Icc lower R := fun z => ⟨w z,hw z⟩
    refine ⟨W',?_⟩
    change G.IsContact rule D p q v c R y w
    exact (G.contact_local_congr G rule hD₀ hD (fun _ _ _ => rfl)
      p q v c R hR y (fun z => min (W z) R) w (fun _ _ _ _ => rfl)
      (fun z hz => by rw [show w z = min (W z) R from if_pos hz])).mp hc
  · rintro ⟨W,hW⟩
    exact ⟨fun z => W z,hW⟩

end Game

section Closed

variable [PseudoMetricSpace X] [TopologicalSpace Z]

/-- With compact-valued heights, the exact contact witness relation
is closed in the varying reward parameter and height. -/
theorem contactWitness_closed (next : X → I → J → X)
    (pay : Z → PayoffField X I J) (hpay : ∀ x i j, Continuous (fun z => pay z x i j))
    (rule : Rule) (D : ℝ) (p q : X → ℝ) (v c R lower : ℝ) (y : X) :
    IsClosed {ζ : Z × (X → Icc lower R) |
      (Game.mk (pay ζ.1) next).IsContact rule D p q v c R y (fun x => ζ.2 x)} := by
  let W := fun (ζ : Z × (X → Icc lower R)) x => ((ζ.2 x : Icc lower R) : ℝ)
  let g := fun (ζ : Z × (X → Icc lower R)) => pay ζ.1
  have hW (x : X) : Continuous (fun ζ : Z × (X → Icc lower R) => W ζ x) :=
    continuous_subtype_val.comp ((continuous_apply x).comp continuous_snd)
  have hg (x : X) (i : I) (j : J) : Continuous (fun ζ : Z × (X → Icc lower R) => g ζ x i j) :=
    (hpay x i j).comp continuous_fst
  let C₀ : Set (Z × (X → Icc lower R)) := {ζ | W ζ y = 0}
  let C₁ (x : X) : Set (Z × (X → Icc lower R)) :=
    {ζ | q x-p x-(q y-p y)-v*dist x y ≤ W ζ x}
  let C₂ (x : X) (h : ℕ) : Set (Z × (X → Icc lower R)) :=
    {ζ | W ζ x < R → ((Game.mk (g ζ) next).S rule)^[h] (fun z => p z+W ζ z) x ≤
      p x+W ζ x-c*h}
  have hC₀ : IsClosed C₀ := isClosed_eq (hW y) continuous_const
  have hC₁ (x : X) : IsClosed (C₁ x) := isClosed_le continuous_const (hW x)
  have hC₂ (x : X) (h : ℕ) : IsClosed (C₂ x h) := by
    let eval := fun (ζ : Z × (X → Icc lower R)) =>
      ((Game.mk (g ζ) next).S rule)^[h] (fun z => p z+W ζ z) x
    have hEval : Continuous eval := continuous_S_iterate next g hg rule
      (fun ζ z => p z+W ζ z) (fun z => continuous_const.add (hW z)) h x
    have hEq : C₂ x h =
        {ζ | R ≤ W ζ x} ∪ {ζ | eval ζ ≤ p x+W ζ x-c*h} := by
      ext ζ
      change (W ζ x < R → eval ζ ≤ p x+W ζ x-c*h) ↔
        R ≤ W ζ x ∨ eval ζ ≤ p x+W ζ x-c*h
      by_cases hlt : W ζ x < R
      · simp [hlt,not_le.mpr hlt]
      · simp [hlt,le_of_not_gt hlt]
    rw [hEq]
    exact (isClosed_le continuous_const (hW x)).union
      (isClosed_le hEval ((continuous_const.add (hW x)).sub continuous_const))
  have hcontact : {ζ : Z × (X → Icc lower R) |
      (Game.mk (pay ζ.1) next).IsContact rule D p q v c R y (fun x => ζ.2 x)} =
      C₀ ∩ ((⋂ x : X, ⋂ _ : dist x y ≤ R, C₁ x) ∩
        (⋂ x : X, ⋂ h : ℕ, ⋂ _ : 0 < h, ⋂ _ : dist x y+D*h ≤ R, C₂ x h)) := by
    ext ζ
    simp only [Game.IsContact,C₀,C₁,C₂,W,g,mem_setOf_eq,mem_inter_iff,mem_iInter]
  rw [hcontact]
  exact hC₀.inter ((isClosed_iInter fun x => isClosed_iInter fun _ => hC₁ x).inter
    (isClosed_iInter fun x => isClosed_iInter fun h => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => hC₂ x h))

/-- Compact projection of the capped height cube. -/
theorem contactAt_closed (next : X → I → J → X)
    (pay : Z → PayoffField X I J) (hpay : ∀ x i j, Continuous (fun z => pay z x i j))
    (rule : Rule) {D : ℝ} (hD₀ : 0 ≤ D) (hD : ∀ x i j, dist (next x i j) x ≤ D)
    (p q : X → ℝ) (v c R lower : ℝ) (hR : 0 ≤ R) (hlower : lower ≤ 0)
    (y : X) (hcone : ∀ z, dist z y ≤ R →
      lower ≤ q z-p z-(q y-p y)-v*dist z y ∧ q z-p z-(q y-p y)-v*dist z y ≤ R) :
    IsClosed {ζ | ∃ W, (Game.mk (pay ζ) next).IsContact rule D p q v c R y W} := by
  letI : CompactSpace (Icc lower R) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc := contactWitness_closed next pay hpay rule D p q v c R lower y
  have hclosed := isClosedMap_fst_of_compactSpace _ hc
  have he : Prod.fst '' {ζ : Z × (X → Icc lower R) |
      (Game.mk (pay ζ.1) next).IsContact rule D p q v c R y (fun x => ζ.2 x)} =
      {ζ | ∃ W, (Game.mk (pay ζ) next).IsContact rule D p q v c R y W} := by
    ext ζ
    simp only [mem_image,mem_setOf_eq,Prod.exists]
    rw [(Game.mk (pay ζ) next).contact_bounded_witness rule hD₀ hD p q v c R lower hR hlower y hcone]
    constructor
    · rintro ⟨u,W,hW,rfl⟩
      exact ⟨W,hW⟩
    · rintro ⟨W,hW⟩
      exact ⟨ζ,W,hW,rfl⟩
  exact he ▸ hclosed

end Closed
end
end FiniteRange.Games
