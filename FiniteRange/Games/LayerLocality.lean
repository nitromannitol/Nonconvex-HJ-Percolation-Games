import FiniteRange.Games.Oriented
import FiniteRange.Games.RandomField

/-! O1: strictly oriented finite evaluations depend only on a finite
interval of integer levels. This provides both the initial trivial
revealing field and the final complete revealing field. -/

open MeasureTheory

namespace FiniteRange.Games

noncomputable section

variable {X I J Ω : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

namespace Game

/-- At most n increments of height bounded between 1 and U can occur
before the terminal age. Agreement of all payoffs in this band suffices. -/
theorem oriented_total_local (G H : Game X I J) (rule : Rule) (height : X → ℤ)
    (U : ℤ) (hU : 0≤U) (hnext : ∀ x i j, G.next x i j=H.next x i j)
    (hjump : ∀ x i j, height x≤height (G.next x i j) ∧ height (G.next x i j)≤height x+U)
    (n : ℕ) (x : X)
    (hpay : ∀ y, height x≤height y → height y≤height x+U*n → ∀ i j, G.reward y i j=H.reward y i j) :
    G.total rule n x=H.total rule n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change G.T rule (G.total rule n) x=H.T rule (H.total rule n) x
    simp only [T,bellman,one_mul]
    congr 1
    funext i j
    rw [hpay x le_rfl (by exact le_add_of_nonneg_right (mul_nonneg hU (Int.natCast_nonneg _))),← hnext]
    rw [ih (G.next x i j)]
    intro y hyl hyu
    apply hpay y ((hjump x i j).1.trans hyl)
    push_cast
    linarith [(hjump x i j).2]

end Game

/-- Read only the site vectors in a prescribed set. -/
def restrictField (g : Ω → PayoffField X I J) (S : Set X) : Ω → (S → SiteVector I J) :=
  fun ω x => g ω x

variable [MeasurableSpace Ω]

theorem restrictionSigma_comap (g : Ω → PayoffField X I J) (S : Set X) :
    restrictionSigma g S=MeasurableSpace.comap (restrictField g S) inferInstance := by
  simp only [restrictionSigma,MeasurableSpace.pi,MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp,Function.comp_def,restrictField]

theorem restrictField_measurable (g : Ω → PayoffField X I J) (hg : Measurable g) (S : Set X) :
    Measurable (restrictField g S) := measurable_pi_iff.mpr
      (fun x => (measurable_pi_apply x.val).comp hg)

theorem restrictionSigma_subset (g : Ω → PayoffField X I J) {S T : Set X} (h : S⊆T) :
    restrictionSigma g S≤restrictionSigma g T := by
  refine iSup_le ?_
  intro x
  exact le_iSup (fun y : T => MeasurableSpace.comap (fun ω => g ω y) inferInstance) ⟨x,h x.property⟩

theorem restrictionSigma_empty (g : Ω → PayoffField X I J) : restrictionSigma g ∅=⊥ := by
  simp [restrictionSigma]

theorem restrictionSigma_le (g : Ω → PayoffField X I J) (hg : Measurable g) (S : Set X) :
    restrictionSigma g S≤‹MeasurableSpace Ω› := by
  rw [restrictionSigma_comap]
  exact (restrictField_measurable g hg S).comap_le

/-- Reconstruction of a field from its restricted readout with zero
values outside the disclosed sites. -/
def zeroOutside (S : Set X) (G : S → SiteVector I J) : PayoffField X I J :=
  by classical exact fun x => if h : x∈S then G ⟨x,h⟩ else 0

theorem zeroOutside_measurable (S : Set X) : Measurable (zeroOutside (I := I) (J := J) S) := by
  classical
  apply measurable_pi_iff.mpr
  intro x
  by_cases hx : x∈S
  · simpa only [zeroOutside,dif_pos hx] using (measurable_pi_apply (⟨x,hx⟩:S))
  · simpa only [zeroOutside,dif_neg hx] using (measurable_const : Measurable (fun _ : S → SiteVector I J => (0 : SiteVector I J)))

end
end FiniteRange.Games
