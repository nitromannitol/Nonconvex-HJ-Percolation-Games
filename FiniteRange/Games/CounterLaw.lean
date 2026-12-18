import FiniteRange.Games.Embedding
import FiniteRange.Games.RandomField
import Mathlib.Probability.Distributions.Bernoulli

/-! ## C1, C6: a probability space with independent bond indicators

The product law is built in mathlib. The inner product consists of the
two bits at one site, and the outer product gives independent sites.
-/

open MeasureTheory ProbabilityTheory

namespace FiniteRange.Games.Counterexample

noncomputable section

abbrev BondField (X : Type*) := X → Bool → Bool

def bondPairLaw (p : unitInterval) : Measure (Bool → Bool) :=
  Measure.infinitePi (fun _ : Bool => bernoulliMeasure true false p)

instance bondPairLaw_probability (p : unitInterval) : IsProbabilityMeasure (bondPairLaw p) := by
  unfold bondPairLaw
  infer_instance

def bondLaw (X : Type*) (p : unitInterval) : Measure (BondField X) :=
  Measure.infinitePi (fun _ : X => bondPairLaw p)

instance bondLaw_probability (X : Type*) (p : unitInterval) : IsProbabilityMeasure (bondLaw X p) := by
  unfold bondLaw
  infer_instance

theorem siteBits_independent (X : Type*) (p : unitInterval) :
    iIndepFun (fun (x : X) (ω : BondField X) => ω x) (bondLaw X p) :=
  iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)

theorem siteBits_law (X : Type*) (p : unitInterval) (x : X) :
    (bondLaw X p).map (fun ω => ω x) = bondPairLaw p :=
  Measure.infinitePi_map_eval _ x

theorem individualBond_law (X : Type*) (p : unitInterval) (x : X) (i : Bool) :
    (bondLaw X p).map (fun ω => ω x i) = bernoulliMeasure true false p := by
  rw [show (fun ω : BondField X => ω x i) = (fun bits : Bool→Bool => bits i) ∘
    (fun ω => ω x) from rfl, ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply x),
    siteBits_law]
  exact Measure.infinitePi_map_eval _ i

/-- Independence of every individual downward bond, including the two
different downward directions at one site. -/
theorem individualBond_independent (X : Type*) (p : unitInterval) :
    iIndepFun (fun (a : X × Bool) (ω : BondField X) => ω a.1 a.2) (bondLaw X p) := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun a => (measurable_pi_apply a.2).comp (measurable_pi_apply a.1))).2
  simp_rw [individualBond_law]
  exact Measure.infinitePi_map_curry_symm
    (fun (_ : X) (_ : Bool) => bernoulliMeasure true false p)

/-- The deterministic site vector map, reading only the two local bits. -/
def sitePayment (bits : Bool → Bool) : SiteVector Row Column :=
  payment (X := Unit) (fun _ => bits) ()

theorem payment_local {X : Type*} (ω : BondField X) (x : X) :
    payment ω x = sitePayment (ω x) := by
  funext i j
  cases i <;> rfl

theorem sitePayment_measurable : Measurable sitePayment :=
  measurable_of_finite _

/-- The literal payoff field of the four-by-eight game is i.i.d. as a
field of vectors. Its coordinates within a site need not be independent. -/
theorem planar_iid_payoff (X : Type*) (p : unitInterval) :
    IidSiteVectors (bondLaw X p) (fun ω : BondField X => payment ω) := by
  have he : (fun (x : X) (ω : BondField X) => payment ω x) =
      (fun x => sitePayment ∘ (fun ω => ω x)) := by
    funext x ω
    exact payment_local ω x
  constructor
  · rw [he]
    exact (siteBits_independent X p).comp (fun _ => sitePayment) (fun _ => sitePayment_measurable)
  · intro x y
    have hid : IdentDistrib (fun ω : BondField X => ω x) (fun ω => ω y)
        (bondLaw X p) (bondLaw X p) :=
      ⟨(measurable_pi_apply x).aemeasurable, (measurable_pi_apply y).aemeasurable,
        (siteBits_law X p x).trans (siteBits_law X p y).symm⟩
    have h := hid.comp sitePayment_measurable
    rw [show (fun ω : BondField X => payment ω x) = sitePayment ∘ (fun ω => ω x)
      from funext (fun ω => payment_local ω x),
      show (fun ω : BondField X => payment ω y) = sitePayment ∘ (fun ω => ω y)
      from funext (fun ω => payment_local ω y)]
    exact h

/-- Payoff vector map for the extended array in all higher dimensions. -/
def paddedSitePayment {K : Type*} (anchor : Column) (bits : Bool → Bool) :
    SiteVector (Option Row) (Column ⊕ K)
  | none, _ => 0
  | some i, .inl j => sitePayment bits i j
  | some i, .inr _ => sitePayment bits i anchor

theorem padded_iid_payoff {X K : Type*} [AddCommGroup X] [Fintype K]
    (p : unitInterval) (u : Bool → X) (anchor : Column) (extraNext : X → K → X) :
    IidSiteVectors (bondLaw X p) (fun ω : BondField X => ((game u ω).pad anchor extraNext).reward) := by
  let F := paddedSitePayment (K := K) anchor
  have hm : Measurable F := measurable_of_finite _
  have he (x : X) : (fun ω : BondField X => ((game u ω).pad anchor extraNext).reward x) =
      F ∘ (fun ω => ω x) := by
    funext ω i j
    cases i <;> cases j <;> rfl
  constructor
  · rw [show (fun x (ω : BondField X) => ((game u ω).pad anchor extraNext).reward x) =
      (fun x => F ∘ (fun ω => ω x)) from funext he]
    exact (siteBits_independent X p).comp (fun _ => F) (fun _ => hm)
  · intro x y
    have hid : IdentDistrib (fun ω : BondField X => ω x) (fun ω => ω y)
        (bondLaw X p) (bondLaw X p) :=
      ⟨(measurable_pi_apply x).aemeasurable, (measurable_pi_apply y).aemeasurable,
        (siteBits_law X p x).trans (siteBits_law X p y).symm⟩
    rw [he x, he y]
    exact hid.comp hm

end
end FiniteRange.Games.Counterexample
