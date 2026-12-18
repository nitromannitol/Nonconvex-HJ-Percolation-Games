import FiniteRange.Games.RecordPacking
import FiniteRange.Games.MarkedPath

/-! O4: deterministic marked-block count follows from a bound on
separated marked departures for every feasible list. -/

open MeasureTheory
open scoped Classical
namespace FiniteRange.Games
noncomputable section

theorem record_mark_count (h : ℕ→ℝ) (bad mark : ℕ→Prop) (B : ℕ) {a W R θ : ℝ}
    (ha : 0<a) (hW : 0≤W) (hstep : ∀ i, |h (i+1)-h i|≤W)
    (hgood : ∀ i, ¬bad i → a≤h (i+1)-h i)
    (near : ℕ→ℕ→Prop) (hself : ∀ i, near i i) (hsym : ∀ i j, near i j→near j i)
    (hnear : ∀ i<B, ∀ j<B, near i j → |h i-h j|≤R)
    (K : ℕ) (hK : R+2*W≤K*(a/2))
    (hpack : ∀ T : Finset ℕ, T⊆Finset.range B →
      (∀ i∈T,∀ j∈T,i≠j→¬near i j) → (∀ i∈T,mark i) →
      ((2*K+3:ℕ):ℝ)*T.card≤θ*B) :
    (∑ i∈Finset.range B, slowCount mark i)≤θ*B+(1+2*W/a)*∑ i∈Finset.range B,slowCount bad i := by
  let S := (Finset.range B).filter (fun i => mark i ∧ a/2≤endpointRecord h (i+1)-endpointRecord h i)
  have hSsub : S⊆Finset.range B := Finset.filter_subset _ _
  obtain ⟨T,hT,hsep,hcard⟩ := fast_record_packing h S near (half_pos ha)
    (fun i _ => hstep i) (fun i hi => (Finset.mem_filter.mp hi).2.2) hself hsym
    (fun i hi j hj => hnear i (Finset.mem_range.mp (hSsub hi)) j (Finset.mem_range.mp (hSsub hj))) K hK
  have hsize : (S.card:ℝ)≤θ*B := (by exact_mod_cast hcard : (S.card:ℝ)≤((2*K+3:ℕ):ℝ)*T.card).trans
      (hpack T (hT.trans hSsub) hsep (fun i hi => (Finset.mem_filter.mp (hT hi)).2.1))
  have hsum := record_misses_le_bad h bad ha hW (fun i => (abs_le.mp (hstep i)).1) hgood B
  have hpt (i : ℕ) (hi : i∈Finset.range B) : slowCount mark i≤
      (if i∈S then (1:ℝ) else 0)+slowCount bad i+missedFast h bad a i := by
    by_cases hm : mark i <;> by_cases hb : bad i <;> by_cases hf : a/2≤endpointRecord h (i+1)-endpointRecord h i <;>
      simp [slowCount,missedFast,S,hi,hm,hb,hf,← not_le] <;> norm_num
  have hh := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hh
  have he : (∑ i∈Finset.range B,if i∈S then (1:ℝ) else 0)=(S.card:ℝ) := by
    rw [← Finset.sum_filter]
    have hfilter : (Finset.range B).filter (fun i=>i∈S)=S := Finset.filter_mem_eq_inter
      |>.trans (Finset.inter_eq_right.mpr hSsub)
    rw [hfilter]
    simp
  rw [he] at hh
  linarith only [hh,hsum,hsize]

theorem linearPotential_height_dist {d : ℕ} (u : Space d) (x y : Site d) :
    |linearPotential u x-linearPotential u y|≤‖u‖*dist (embed x) (embed y) := by
  rw [← map_sub]
  have he : embed (x-y)=embed x-embed y := by
    apply eq_sub_iff_add_eq.mpr
    rw [← embed_add,sub_add_cancel]
  simpa [he,dist_eq_norm] using linearPotential_bound u (x-y)

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
variable [Fintype A] [Nonempty A] {d : ℕ}

theorem marked_record_event (g : Ω→PayoffField (Site d) A Unit) {ρ r : ℝ}
    (hr : 0<r) (hρ : ρ<r) (hdep : ∀ S T : Set (Site d), SeparatedBy (fun x y => dist (embed x) (embed y)) ρ S T →
      ProbabilityTheory.Indep (restrictionSigma g S) (restrictionSigma g T) μ)
    (D l B : ℕ) (hl : 1≤l) (x : Site d) (mark : Site d→Set Ω)
    (hm : ∀ x, MeasurableSet[restrictionSigma g {y | dist (embed y) (embed x)≤D*l}] (mark x))
    (u : Space d) {a c θ : ℝ} (ha : 0<a) (hc : 0<c) (hθ : 0<θ)
    (K : ℕ) (hK : ‖u‖*(4*D+r)≤K*(a/2))
    (hp : ∀ x, μ.real (mark x)≤Real.exp (-c*l)) :
    ∃ E : Set Ω, μ.real E≤((2*D*l+1:ℝ)^d*2)^B*Real.exp (-c*l*θ*B/(2*K+3:ℕ)) ∧
      ∀ ω∉E, ∀ z : ℕ→Site d, z 0=x →
        (∀ n, dist (embed (z (n+1))) (embed (z n))≤D*l) →
        ∀ bad : ℕ→Prop, (∀ n, ¬bad n → a*l≤linearPotential u (z (n+1))-linearPotential u (z n)) →
        (∑ i∈Finset.range B, slowCount (fun i => ω∈mark (z i)) i)≤
          θ*B+(1+2*‖u‖*D/a)*∑ i∈Finset.range B,slowCount bad i := by
  obtain ⟨E,hE,hpack⟩ := marked_departure_union_bound g hr hρ hdep D l B x mark hm hc hθ (2*K+3) (by omega) hp
  refine ⟨E,hE,?_⟩
  intro ω hω z hz hstep bad hgood
  let h := fun n => linearPotential u (z n)
  let near := fun i j => dist (embed (z i)) (embed (z j))≤2*(D:ℝ)*l+r
  have hl' : (1:ℝ)≤l := by exact_mod_cast hl
  have hK' : ‖u‖*(2*D*l+r)+2*(‖u‖*D*l)≤K*(a*l/2) := by
    have hh := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α:=ℝ) l)
    have hh' := mul_le_mul_of_nonneg_left (show r≤r*l by nlinarith only [hr,hl',mul_nonneg hr.le (sub_nonneg.mpr hl')]) (norm_nonneg u)
    nlinarith only [hh,hh']
  have hh := record_mark_count h bad (fun i => ω∈mark (z i)) B (show 0<a*l by positivity)
    (show 0≤‖u‖*D*l by positivity) (fun i => (linearPotential_height_dist u _ _).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hstep i) (norm_nonneg u))) hgood
    near (fun i => by dsimp [near]; rw [dist_self]; positivity)
    (fun i j hij => by simpa [near,dist_comm] using hij)
    (fun i _ j _ hij => (linearPotential_height_dist u _ _).trans (mul_le_mul_of_nonneg_left hij (norm_nonneg u))) K hK'
    (by
      intro T hT hsep hmark
      let e : {i : ℕ // i<B} ↪ Fin B := ⟨fun i => ⟨i.val,i.property⟩,fun i j h => Subtype.ext (congrArg Fin.val h)⟩
      let U := (T.subtype (fun i=>i<B)).map e
      have hU : U.card=T.card := by
        rw [Finset.card_map,Finset.card_subtype,Finset.filter_true_of_mem]
        exact fun i hi => Finset.mem_range.mp (hT hi)
      have hmem (i : Fin B) (hi : i∈U) : i.val∈T := by
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
        exact Finset.mem_subtype.mp hj
      have h := hpack ω hω z hz (fun i _ => hstep i) U
        (by
          intro i hi j hj hij
          have hi' : i.val∈T := hmem i hi
          have hj' : j.val∈T := hmem j hj
          exact (lt_of_not_ge (hsep i.val hi' j.val hj' (fun he => hij (Fin.ext he)))).le)
        (fun i hi => hmark i.val (hmem i hi))
      rw [hU] at h
      exact h.le)
  have he : 1+2*(‖u‖*D*l)/(a*l)=1+2*‖u‖*D/a := by
    field_simp
  rw [he] at hh
  exact hh

end
end FiniteRange.Games
