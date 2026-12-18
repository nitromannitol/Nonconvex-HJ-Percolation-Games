import FiniteRange.Games.Criteria
import FiniteRange.Games.Discount
import FiniteRange.Games.MoveLattice

/-! G1/O2, rank zero. If the move span has rank zero, both normalized
evaluations are exactly the possibly random one-turn value at the start. -/
open Filter Topology MeasureTheory
namespace FiniteRange.Games
noncomputable section
variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem Game.zeroMove_discountValue (G : Game X I J) (rule : Rule) {r M : ℝ}
    (hr : 0<r) (hr' : r≤1) (hM : 0≤M) (hpay : ∀ x i j, |G.reward x i j|≤M)
    (x : X) (hstay : ∀ i j, G.next x i j=x) :
    G.discountValue rule r x=matrixValue rule (G.reward x) := by
  have ht := G.discount_tendsto rule hr hr' hM hpay x
  have he (n : ℕ) : G.discountTrunc rule r n x=(1-(1-r)^n)*matrixValue rule (G.reward x) := by
    unfold Game.discountTrunc
    rw [G.zeroMove_evaluation rule r (1-r) x hstay hr.le,weightMass_discount]
  have hp : Tendsto (fun n : ℕ => (1-r)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr') (by linarith)
  apply tendsto_nhds_unique ht
  simp_rw [he]
  simpa only [sub_zero,one_mul] using ((tendsto_const_nhds (x:=(1:ℝ))).sub hp).mul_const (matrixValue rule (G.reward x))

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] in
theorem zero_rank_moves (q : I→J→Site d) (h : Module.finrank ℝ (moveSpan q)=0) :
    ∀ i j, q i j=0 := by
  intro i j
  have he : embed (q i j)=0 := by
    let p : moveSpan q := ⟨embed (q i j),Submodule.subset_span ⟨(i,j),rfl⟩⟩
    haveI : Subsingleton (moveSpan q) := Module.finrank_zero_iff.mp h
    have hp : p=0 := Subsingleton.elim p 0
    exact congrArg Subtype.val hp
  exact embed_injective (by rw [he,embed_zero])

theorem rank_zero_evaluations (q : I→J→Site d) (g : Ω→PayoffField (Site d) I J)
    (rule : Rule) (hrank : Module.finrank ℝ (moveSpan q)=0)
    {M : ℝ} (hM : 0≤M) (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M) :
    ∀ᵐ ω ∂μ, ∀ (x : Site d) (p : Space d),
      (∀ n : ℕ, 0<n → (sampleGame q g ω p).average rule n x=matrixValue rule (g ω x)) ∧
      (∀ r : ℝ, 0<r → r≤1 → (sampleGame q g ω p).discountValue rule r x=matrixValue rule (g ω x)) := by
  have hzero := zero_rank_moves q hrank
  filter_upwards [hpay] with ω hw x p
  let G := sampleGame q g ω p
  have hstay (i : I) (j : J) : G.next x i j=x := by
    change x+q i j=x
    rw [hzero,add_zero]
  have he : G.reward=g ω := by
    funext y i j
    change g ω y i j-linearPotential p (q i j)=g ω y i j
    rw [hzero,map_zero,sub_zero]
  have hp' (y : Site d) (i : I) (j : J) : |G.reward y i j|≤M := by
    rw [he]; exact hw y i j
  constructor
  · intro n hn
    change G.average rule n x=_
    rw [G.zeroMove_average rule hn x hstay,he]
  · intro r hr hr'
    change G.discountValue rule r x=_
    rw [G.zeroMove_discountValue rule hr hr' hM hp' x hstay,he]

end
end FiniteRange.Games
