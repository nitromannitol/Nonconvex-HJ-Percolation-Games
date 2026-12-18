import FiniteRange.Shared.PeakContradiction
import FiniteRange.Shared.BoundarySample
import FiniteRange.Shared.AffineInduction

/-! HJ Proposition 2.3, including convexity. The probability input on the
frontier is used only after deriving the slope cap for the whole body. -/
open Set Metric Filter MeasureTheory ProbabilityTheory
namespace FiniteRange.HJ
open FiniteRange.Shared
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d n : ℕ} {S : Ω → Evolution d} {H : Ω → Hamiltonian d}
    {ρ a b c C M η : ℝ} {p : Space d}

def PlaneLocal (S : Ω → Evolution d) (H : Ω → Hamiltonian d) (P M : ℝ) :=
  ∀ q, ‖q‖ ≤ P → ∀ t > 0, ∀ x u, MeasurableSet[restrictionSigma H (closedBall x (M*t))]
    {ω | u < affineDecrease (S ω) t x q}

theorem boundary_body (hd : 2 ≤ d) (h : AffineLaw μ (affineField S)) (hn : n+1 ≠ 0)
    (htan : TangentConvergence μ (reversedField (affineField S)) hn)
    (prev : ∀ h' : n ≠ 0, levelU μ h' (affineField S) = levelV μ h' (affineField S))
    (ha : ¬ Plateau (levelV μ hn (affineField S)) a) (hp : levelV μ hn (affineField S) p = a)
    (hab : a < b) (hbc : b < c) (he : 0 < η) (hhigh : c+η < levelU μ hn (affineField S) p)
    (hdet : PlaneBounds S p c C M)
    (hdep : ∀ E F : Set (Space d), MeasurableSet E → MeasurableSet F →
      SeparatedBy ρ E F → Indep (restrictionSigma H E) (restrictionSigma H F) μ)
    (hloc : PlaneLocal S H (witnessCap p C) M) :
    ∃ K : Set (Space d), IsCompact K ∧ StrictConvex ℝ K ∧ p ∈ interior K ∧
      ∀ x ∈ frontier K, levelV μ hn (affineField S) x < a ∧ b ≤ levelU μ hn (affineField S) x := by
  classical
  let P := witnessCap p C
  let V := levelV μ hn (affineField S)
  let U := levelU μ hn (affineField S)
  let L := {x : Space d | ‖x‖ ≤ P ∧ (V x = a ∨ U x < b)}
  have hM := zero_lt_one.trans_le hdet.speed
  have hP : 1 ≤ P := by unfold P witnessCap; linarith [hdet.constant,norm_nonneg p]
  have hP' := zero_lt_one.trans_le hP
  have hpL : p ∈ L := ⟨by unfold P witnessCap; linarith [hdet.constant],Or.inl hp⟩
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (show (0:ℝ) < min 1 (1/(8*M)*(c-b)/8)
    from lt_min one_pos (by have := sub_pos.mpr hbc; positivity))
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hδ'
  obtain ⟨m,q,hs,hdj⟩ := terminal_slopes hpL hP' hδ (fun _ hx => hx.1)
  have hq (i : ℕ) (hi : i ≤ m) : ‖q i‖ ≤ P := (hs.low i hi).1
  let K := slopeBody (slopeHull q m) δ P
  have hm : p ∈ slopeHull q m := hs.start ▸ slopeHull_mem q (Nat.zero_le m)
  have hc := slopeHull_compact q m
  have hK : IsCompact K := compact_body hδ hc ⟨p,hm⟩ (slopeHull_bound hq)
  have hconv : StrictConvex ℝ K := strict_body hP' hδ hc ⟨p,hm⟩ (convex_convexHull ℝ _)
  have hi : p ∈ interior K := hull_interior hP' hδ (slopeHull_bound hq) hm
  let Q := (Finset.range (m+1)).image q
  have hmem (i : ℕ) (hi : i ≤ m) : q i ∈ Q :=
    Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
  have hL (x) (hx : x ∈ Q) : x ∈ L := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hs.low i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hw := sphere_witness (b := b) hdet he hδ (by linarith) hq hs Q hmem
  have sample (u : ℝ) (hu : a < u) (Aux : ℝ → Ω → Prop)
      (haux : LogTail (n+1) (fun t => μ.real {ω | ¬ Aux t ω})) :
      ∃ᶠ T : ℝ in atTop, ∃ ω y r w, SphereWitness (S ω) p K δ M T c C η y r w ∧ Aux T ω ∧
        ∃ᶠ t in atTop, affineDecrease (S ω) t 0 p < u := by
    have hz := boundary_sample h hn htan prev ha hp hab hbc hhigh hu hdet.speed
      (one_le_pow₀ one_le_two : (1:ℝ) ≤ 2^(m+1)) hP Q (fun x hx => (hL x hx).1)
      (fun x hx => (hL x hx).2) hdep (fun x hx t ht z => hloc x (hL x hx).1 t ht z _) haux
    refine (hz.and_eventually hw).mono ?_
    rintro T ⟨⟨ω,h₁,h₂,h₃,h₄⟩,hT⟩
    obtain ⟨y,r,w,hw'⟩ := hT ω h₁ h₂
    exact ⟨ω,y,r,w,hw',h₃,h₄⟩
  obtain ⟨_,_,_,_,_,hw₀,_⟩ := (sample b hab (fun _ _ => True) (by
    intro A _
    filter_upwards with t
    simp only [not_true_eq_false,Set.setOf_false,measureReal_empty]; exact (Real.exp_pos _).le)).exists
  have hcap := hw₀.bound hdet.constant hδ
  have hf (x) (hx : x ∈ frontier K) : V x ≠ a ∧ b ≤ U x := by
    have hxp := (hcap x (hK.isClosed.frontier_subset hx)).le
    have hh : x ∉ L := fun hl => Set.disjoint_left.mp hdj hl hx
    exact ⟨fun heq => hh ⟨hxp,Or.inl heq⟩,le_of_not_gt fun hu => hh ⟨hxp,Or.inr hu⟩⟩
  have hrank : 1 < Module.rank ℝ (Space d) := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < d by omega)
  have hconn := frontier_connected hrank hK hconv.convex hi
  have hv : Continuous V := (h.levels hn).2.1
  rcases continuous_sign hv hconn.isPreconnected (fun x hx => (hf x hx).1) with hlt | hgt
  · exact ⟨K,hK,hconv,hi,fun x hx => ⟨hlt x hx,(hf x hx).2⟩⟩
  have hfr : IsCompact (frontier K) := hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset
  obtain ⟨x,hx,hmin⟩ := hfr.exists_isMinOn hconn.nonempty hv.continuousOn
  obtain ⟨k',ha',hk'⟩ := exists_between (lt_min hab (hgt x hx))
  obtain ⟨k,hak,hkk'⟩ := exists_between ha'
  obtain ⟨u,hau,huk⟩ := exists_between hak
  let Bad := fun T ω => ∃ t ≥ T^((1:ℝ)/4), ∃ z : Space d, ‖z‖ ≤ T*t ∧
    ∃ q ∈ frontier K, affineDecrease (S ω) t z q < k'
  have hbad : LogTail (n+1) (fun T => μ.real {ω | Bad T ω}) :=
    outside_error h hn hfr (fun z hz => (lt_min_iff.mp hk').2.trans_le (hmin hz))
  have hh := sample u hau (fun T ω => ¬ Bad T ω) (by simpa only [not_not] using hbad)
  have hno := no_high_boundary hdet hδ hd₁.le hK hconv hi (fun z hz => (hcap z hz).le)
    huk (hkk'.trans ((lt_min_iff.mp hk').1.trans hbc)) hkk' η
  obtain ⟨T,⟨ω,y,r,w,hw',hgood,hlo⟩,hno'⟩ := (hh.and_eventually hno).exists
  exact (hgood (hno' ω y r w hw' hlo)).elim

end FiniteRange.HJ
