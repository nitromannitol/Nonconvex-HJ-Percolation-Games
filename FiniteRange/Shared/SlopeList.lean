import FiniteRange.Shared.SlopeBody
import Mathlib.Data.Set.Finite.Lemmas

/-! Termination of the adaptive list of slopes, before sampling the law. -/
open Set Metric
namespace FiniteRange.Shared
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P δ : ℝ} {p : E} {L : Set E} {q : ℕ → E} {n : ℕ}

def slopeHull (q : ℕ → E) (n : ℕ) := convexHull ℝ (q '' Iic n)

theorem slopeHull_mem (q : ℕ → E) {i n : ℕ} (hi : i ≤ n) : q i ∈ slopeHull q n :=
  subset_convexHull ℝ _ (mem_image_of_mem q hi)

theorem slopeHull_compact (q : ℕ → E) (n : ℕ) : IsCompact (slopeHull q n) :=
  ((finite_Iic n).image q).isCompact_convexHull ℝ

theorem slopeHull_bound (h : ∀ i ≤ n, ‖q i‖ ≤ P) : ∀ x ∈ slopeHull q n, ‖x‖ ≤ P := by
  have hs : q '' Iic n ⊆ closedBall 0 P := by
    rintro _ ⟨i,hi,rfl⟩
    simpa [mem_closedBall] using h i hi
  intro x hx
  simpa [mem_closedBall] using convexHull_min hs (convex_closedBall (0 : E) P) hx

structure SlopeList (L : Set E) (p : E) (δ P : ℝ) (q : ℕ → E) (n : ℕ) : Prop where
  start : q 0 = p
  low : ∀ i ≤ n, q i ∈ L
  step : ∀ i < n, q (i+1) ∈ frontier (slopeBody (slopeHull q i) δ P)

theorem SlopeList.extend (h : SlopeList L p δ P q n) {x : E} (hx : x ∈ L)
    (hf : x ∈ frontier (slopeBody (slopeHull q n) δ P)) :
    ∃ r, SlopeList L p δ P r (n+1) := by
  let r := fun i => if i ≤ n then q i else x
  have he (i : ℕ) (hi : i ≤ n) : r i = q i := if_pos hi
  have he' : r (n+1) = x := if_neg (by omega)
  refine ⟨r,(he _ (Nat.zero_le n)).trans h.start,?_,?_⟩
  · intro i hi
    rcases hi.eq_or_lt with rfl | hi
    · rwa [he']
    rw [he i (by omega)]
    exact h.low i (by omega)
  intro i hi
  have hh : slopeHull r i = slopeHull q i := by
    unfold slopeHull
    rw [Set.EqOn.image_eq (show EqOn r q (Iic i) from
      fun j hj => he j ((show j ≤ i from hj).trans (by omega)))]
  rw [hh]
  by_cases hn : i = n
  · subst i
    rwa [he']
  rw [he _ (by omega)]
  exact h.step i (by omega)

theorem SlopeList.separated (h : SlopeList L p δ P q n)
    (hP : 0 < P) (hδ : 0 < δ) (hb : ∀ x ∈ L, ‖x‖ ≤ P)
    {i j : ℕ} (hij : i < j) (hj : j ≤ n) : δ ≤ dist (q j) (q i) := by
  cases j with
  | zero => omega
  | succ j =>
    exact (boundary_far hP hδ (hb _ (h.low _ hj)) (h.step j (by omega))).trans
      (infDist_le_dist_of_mem (slopeHull_mem q (by omega)))

theorem terminal_slopes [ProperSpace E] (hp : p ∈ L)
    (hP : 0 < P) (hδ : 0 < δ) (hb : ∀ x ∈ L, ‖x‖ ≤ P) :
    ∃ n q, SlopeList L p δ P q n ∧ Disjoint L (frontier (slopeBody (slopeHull q n) δ P)) := by
  classical
  obtain ⟨s,_,hs,hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : E) P)
    (half_pos hδ)
  letI := hs.fintype
  let N := {n : ℕ | ∃ q, SlopeList L p δ P q n}
  have hN : N.Finite := by
    apply (finite_Iic (Fintype.card s)).subset
    rintro n ⟨q,hq⟩
    have hv (i : Fin (n+1)) : ∃ y : s, dist (q i) y < δ/2 := by
      have hball : q i ∈ closedBall 0 P := by
        simpa [mem_closedBall] using hb _ (hq.low i (by omega))
      obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp (hcov hball)
      exact ⟨⟨y,hy⟩,hd⟩
    choose f hf using hv
    have hlt (i j : Fin (n+1)) (he : f i = f j) : dist (q i) (q j) < δ := by
      have hfi := hf i
      rw [he] at hfi
      linarith [hf j,dist_triangle_right (q i) (q j) (f j).val]
    have hinj : Function.Injective f := by
      intro i j he
      rcases lt_trichotomy i.val j.val with hij | hij | hij
      · exact ((hlt j i he.symm).not_ge (hq.separated hP hδ hb hij (by omega))).elim
      · exact Fin.ext hij
      exact ((hlt i j he).not_ge (hq.separated hP hδ hb hij (by omega))).elim
    have hcard := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at hcard
    exact (Nat.le_succ n).trans hcard
  have hn : N.Nonempty :=
    ⟨0,fun _ => p,rfl,fun _ _ => hp,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨n,⟨q,hq⟩,hmax⟩ := Set.exists_max_image N id hN hn
  refine ⟨n,q,hq,Set.disjoint_left.mpr ?_⟩
  intro x hx hf
  exact (Nat.not_succ_le_self n) (hmax (n+1) (hq.extend hx hf))

end
end FiniteRange.Shared
