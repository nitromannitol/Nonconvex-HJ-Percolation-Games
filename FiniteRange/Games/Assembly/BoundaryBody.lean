import FiniteRange.Games.Assembly.OrderedVertex
import FiniteRange.Shared.SlopeList

/-! H9. The finite list and relative slope body are chosen before the
field sample. The low set may use either point or ball convergence. -/
open Set Metric FiniteRange.Shared
open scoped RealInnerProductSpace
namespace FiniteRange.Games
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem boundary_terminal_body (Low : Set E) (p : E) (C δ : ℝ)
    (hC : 1≤C) (hδ : 0<δ) (hδ' : δ≤1/8) (hp : p∈Low) :
    ∃ (n : ℕ) (q : ℕ→E),
      SlopeList {r : E | ‖r‖≤C ∧ p+r∈Low} 0 δ (C+1) q n ∧
      (∀ i≤n, ‖q i‖≤C+1) ∧
      let K := slopeBody (slopeHull q n) δ (C+1)
      Disjoint {r : E | ‖r‖≤C ∧ p+r∈Low} (frontier K) ∧
        IsCompact K ∧ StrictConvex ℝ K ∧ closedBall (0:E) δ⊆K ∧
        (0:E)∈interior K ∧ (∀ r∈K, ‖r‖≤C+1) := by
  let A := C+1
  let L := {r : E | ‖r‖≤C ∧ p+r∈Low}
  have hA : 0<A := by dsimp [A]; linarith only [hC]
  have hzero : (0:E)∈L := by simp [L,hp,show 0≤C by linarith only [hC]]
  obtain ⟨n,q,hlist,hdis⟩ := terminal_slopes hzero hA hδ
    (fun x hx => by dsimp [A]; linarith only [hx.1])
  have hq : ∀ i≤n, ‖q i‖≤C := fun i hi => (hlist.low i hi).1
  let K := slopeBody (slopeHull q n) δ A
  have hh := slopeHull_compact q n
  have hzero : (0:E)∈slopeHull q n := hlist.start ▸ slopeHull_mem q (Nat.zero_le n)
  have hn : (slopeHull q n).Nonempty := ⟨0,hzero⟩
  have hbound : ∀ x∈slopeHull q n, ‖x‖≤A :=
    fun x hx => (slopeHull_bound hq x hx).trans (by dsimp [A]; linarith)
  have hK : IsCompact K := compact_body hδ hh hn hbound
  have hstrict : StrictConvex ℝ K := strict_body hA hδ hh hn (convex_convexHull ℝ _)
  have hball : closedBall (0:E) δ⊆K := by
    intro x hx
    have hx' : ‖x‖≤δ := by simpa [mem_closedBall] using hx
    have hd := (infDist_le_dist_of_mem (x := x) hzero).trans_eq (dist_zero_right x)
    apply (show Shared.gauge (slopeHull q n) δ A x≤2*δ from ?_)
    unfold Shared.gauge
    have hA' : ‖x‖≤A := hx'.trans (by dsimp [A]; linarith only [hδ',hC])
    linarith only [gauge_penalty hA hδ hA',hd,hx']
  have hb : ∀ x∈K, ‖x‖≤A := by
    intro x hx
    obtain ⟨y,hy,he⟩ := hh.exists_infDist_eq_dist hn x
    have h := body_near hδ hx
    rw [he,dist_eq_norm] at h
    have htri := norm_add_le (x-y) y
    rw [sub_add_cancel] at htri
    dsimp [A]
    linarith only [htri,h,hδ',slopeHull_bound hq y hy]
  exact ⟨n,q,hlist,fun i hi => (hq i hi).trans (by linarith),hdis,hK,hstrict,hball,
    hull_interior hA hδ hbound hzero,hb⟩

omit [FiniteDimensional ℝ E] in
/-- A time fraction for the outer support comparison. The constants
depend only on the deterministic slope body and the fixed margins. -/
theorem boundary_support_parameters {K : Set E} (hK : IsCompact K) (hstrict : StrictConvex ℝ K)
    {A D M δ k₁ k₂ : ℝ} (hA : 0<A) (hD : 0<D) (hM : 0≤M) (hδ : 0<δ)
    (hb : ∀ q∈K, ‖q‖≤A) (hk : k₁<k₂) :
    ∃ ε η τ : ℝ, 0<ε ∧ 0<η ∧ 0<τ ∧ k₁+ε*D≤k₂ ∧ D*τ≤η ∧
      (M+|k₁|)*τ≤δ ∧
      ∀ z q : E, q∈K → supportValue K z=⟪q,z⟫ →
        ∀ v : E, ‖v‖≤η*‖z‖ →
          supportValue K (z+v)≤supportValue K z+⟪q,v⟫+ε*‖v‖ := by
  let ε := (k₂-k₁)/(2*D)
  have he : 0<ε := by dsimp [ε]; positivity
  obtain ⟨η,hη,herror⟩ := support_error hK hstrict hA hb he
  let τ := min (η/D) (δ/(M+|k₁|+1))
  have hτ : 0<τ := by dsimp [τ]; positivity
  refine ⟨ε,η,τ,he,hη,hτ,?_,?_,?_,herror⟩
  · have hh : ε*D=(k₂-k₁)/2 := by dsimp [ε]; field_simp
    linarith only [hh,hk]
  · have hh := (le_div_iff₀ hD).mp (min_le_left (η/D) (δ/(M+|k₁|+1)))
    simpa only [mul_comm] using hh
  · have hh := (le_div_iff₀ (show 0<M+|k₁|+1 by positivity)).mp
      (min_le_right (η/D) (δ/(M+|k₁|+1)))
    change τ*(M+|k₁|+1)≤δ at hh
    nlinarith only [hh,hτ]

end
end FiniteRange.Games
