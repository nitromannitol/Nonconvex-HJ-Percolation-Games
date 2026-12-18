import FiniteRange.Games.Assembly.StationarySlopes
import FiniteRange.Games.Assembly.PolicyConclusion

/-! O2. A single event for all translates, compact tilt sets and both
evaluations, allowing random translate-dependent limits. -/
open MeasureTheory Filter Set Topology
namespace FiniteRange.Games
open scoped LatticeDistance
noncomputable section
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}
  (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J) (rule : Rule)

def StationaryEvent (D : ℝ) (ω : Ω) :=
  let V := stationaryValue q g ω rule
  ∀ x : Site d, (∀ p r, V x p ≤ V x r + D*dist p r) ∧
    (∀ y, y-x∈moveGroup q → V y=V x) ∧
    ∀ Q : Set (moveSpan q), IsCompact Q →
      HorizonConverges (fun p : Q => translateGame q x g ω p.val) rule 0 (fun p => V x p.val) ∧
      DiscountConverges (fun p : Q => translateGame q x g ω p.val) rule 0 (fun p => V x p.val)

omit [IsProbabilityMeasure μ] in
theorem stationary_event {M D : ℝ} (hM : 0≤M) (hD : 0<D)
    (hm : ∀ i j, ‖embed (q i j)‖≤D) (hb : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    {s : Set (moveSpan q)} (hd : Dense s) (hct : s.Countable)
    (hp : ∀ p : s, ∀ᵐ ω ∂μ, ∀ x, ∃ v, StationaryPoint q g ω rule p.val.val x v) :
    ∀ᵐ ω ∂μ, StationaryEvent q g rule D ω := by
  letI : Countable s := hct.to_subtype
  filter_upwards [hb,ae_all_iff.mpr hp] with ω hw hv x
  let V := stationaryValue q g ω rule
  obtain ⟨hLip,hhor⟩ := stationary_slope_extension hD hm hd (fun p => hv p x)
  refine ⟨fun p r => ?_,?_,?_⟩
  · have h := hLip.dist_le_mul p r
    rw [Real.dist_eq] at h
    exact sub_le_iff_le_add'.mp (abs_le.mp h).2
  · intro y hy
    funext p
    apply Tendsto.limsup_eq
    rw [Metric.tendsto_nhds]
    intro ε he
    let z : moveGroup q := ⟨y-x,hy⟩
    filter_upwards [hhor {p} isCompact_singleton 1 zero_le_one _ (half_pos he),
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (dist z 0))] with n hn hz
    have hh := hn ⟨p,rfl⟩ z (by rwa [one_mul])
    rw [translateGame_average,show x+z.val=y by dsimp [z]; abel] at hh
    rw [Real.dist_eq]
    exact hh.trans_lt (half_lt_self he)
  · intro Q hQ
    obtain ⟨P,hP⟩ := hQ.isBounded.exists_norm_le
    let B := M+D*|P|
    let G := fun p : Q => translateGame q x g ω p.val
    have hpay (p : Q) (y : moveGroup q) (i : I) (j : J) : |(G p).reward y i j|≤B := by
      dsimp only [G]
      rw [translate_pay]
      exact (sampleGame_bound q g ω p.val.val hw hm _ i j).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left ((hP p.val p.property).trans (le_abs_self P)) hD.le) M)
    have hmove (p : Q) (y : moveGroup q) (i : I) (j : J) : dist ((G p).next y i j) y ≤ D := by
      rw [moveGroup_ambient_dist]
      change dist (embed (y.val+q i j)) (embed y.val) ≤ D
      rw [move_length]
      exact hm i j
    have hbound (p : Q) : |V x p.val| ≤ B := by
      by_contra! h
      obtain ⟨n,hn,hn'⟩ := ((hhor Q hQ 0 le_rfl _ (half_pos (sub_pos.mpr h))).and
        (eventually_gt_atTop 0)).exists
      have h₁ : |(G p).average rule n 0-V x p.val| ≤ (|V x p.val|-B)/2 := hn p 0 (by simp)
      have h₂ := (G p).average_bound rule (hpay p) hn' 0
      have h₃ := abs_add_le ((G p).average rule n 0) (V x p.val-(G p).average rule n 0)
      rw [show ∀ a b : ℝ, a+(b-a)=b from fun a b => by ring,abs_sub_comm (V x p.val)] at h₃
      linarith only [h,h₁,h₂,h₃]
    exact ⟨hhor Q hQ,uniform_discount_of_horizons G rule 0 (fun p => V x p.val)
      (by dsimp [B]; positivity : 0≤B) hD.le hbound hpay hmove (hhor Q hQ)⟩

end
end FiniteRange.Games
