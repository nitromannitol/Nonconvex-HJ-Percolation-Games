import FiniteRange.Games.Assembly.VisitConcatenation
import FiniteRange.Games.Assembly.LatticeOrders

/-! S2. A single player's bounded signed-basis visits are equivalent
to its linear expected visit bound on each translate. The integer
coordinate norm is controlled by the embedded Euclidean norm. -/
namespace FiniteRange.Games
noncomputable section
variable {d : ℕ} {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def SignedBasisVisits (q : I→J→Site d) (rule : Rule) (A : ℝ) : Prop :=
  let G := latticeGame q (fun _ _ _ => 0)
  (∀ k : MoveBasisIndex q, ∀ x, G.ForcesMinVisit rule x (x+latticeBasisVector q k) A ∧
    G.ForcesMinVisit rule x (x-latticeBasisVector q k) A) ∨
  (∀ k : MoveBasisIndex q, ∀ x, G.ForcesMaxVisit rule x (x+latticeBasisVector q k) A ∧
    G.ForcesMaxVisit rule x (x-latticeBasisVector q k) A)

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem lattice_minVisit_signed_basis {K L : Type*} [Fintype K] [Nonempty K] [Fintype L] [Nonempty L]
    (q : I→J→Site d) (G : Game (Site d) K L)
    (rule : Rule) {A : ℝ} (hA : 0≤A)
    (hp : ∀ k x, G.MinVisitBound rule x (x+latticeBasisVector q k) A)
    (hm : ∀ k x, G.MinVisitBound rule x (x-latticeBasisVector q k) A) :
    ∃ C≥(0:ℝ), ∀ x y, y-x∈moveGroup q →
      G.ForcesMinVisit rule x y (C*dist (embed x) (embed y)) := by
  obtain ⟨B,hB,hcoord⟩ := realMoveBasis_coordinate_bound q
  let C := A*((Fintype.card (MoveBasisIndex q):ℝ)*B)
  refine ⟨C,by dsimp [C]; positivity,fun x y hxy => ?_⟩
  let z : moveGroup q := ⟨y-x,hxy⟩
  let m : MoveBasisIndex q→ℤ := fun k => (latticeBasis q).repr z k
  have hrep : x+∑ k, m k • latticeBasisVector q k=y := by
    rw [show ∑ k, m k • latticeBasisVector q k=z.val from latticeBasisVector_sum q z]
    show x+(y-x)=y
    abel
  have hh := G.minVisit_sum (latticeBasisVector q) m hp hm x
  rw [hrep] at hh
  have hn : ‖embed z.val‖=dist (embed x) (embed y) := by
    change ‖embed (y-x)‖=_
    rw [embed_sub,← dist_eq_norm,dist_comm]
  have hsum : ∑ k, |(m k:ℝ)| ≤
      (Fintype.card (MoveBasisIndex q):ℝ)*B*dist (embed x) (embed y) := by
    calc
      _ ≤ ∑ k : MoveBasisIndex q, B*‖embed z.val‖ :=
        Finset.sum_le_sum (fun k _ => hcoord z k)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hn]; ring
  apply Game.MinVisitBound.forces
  intro n
  exact (hh n).trans (by dsimp [C]; nlinarith only [mul_le_mul_of_nonneg_left hsum hA])

theorem signed_basis_linear_visits (q : I→J→Site d) (rule : Rule)
    {A : ℝ} (hA : 0≤A) (h : SignedBasisVisits q rule A) :
    ∃ C≥(0:ℝ), LinearVisits q rule C := by
  let G := latticeGame q (fun _ _ _ => 0)
  rcases h with h|h
  · obtain ⟨C,hC,hh⟩ := lattice_minVisit_signed_basis q G rule hA
      (fun k x => (h k x).1.visitBound) (fun k x => (h k x).2.visitBound)
    exact ⟨C,hC,Or.inl hh⟩
  · obtain ⟨C,hC,hh⟩ := lattice_minVisit_signed_basis q G.reflect rule.reflect hA
      (fun k x => ((h k x).1.reflect).visitBound) (fun k x => ((h k x).2.reflect).visitBound)
    exact ⟨C,hC,Or.inr fun x y hxy => (hh x y hxy).toMax⟩

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem linear_visits_signed_basis (q : I→J→Site d) (rule : Rule)
    {C : ℝ} (hC : 0≤C) (h : LinearVisits q rule C) :
    ∃ A≥(0:ℝ), SignedBasisVisits q rule A := by
  let A := C*(∑ k : MoveBasisIndex q, ‖embed (latticeBasisVector q k)‖)
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  have hb (k : MoveBasisIndex q) : C*‖embed (latticeBasisVector q k)‖≤A :=
    mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f:=fun k : MoveBasisIndex q => ‖embed (latticeBasisVector q k)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ k)) hC
  have hplus (k : MoveBasisIndex q) (x : Site d) :
      (x+latticeBasisVector q k)-x∈moveGroup q := by
    rw [add_sub_cancel_left]; exact (latticeBasis q k).property
  have hminus (k : MoveBasisIndex q) (x : Site d) :
      (x-latticeBasisVector q k)-x∈moveGroup q := by
    rw [show x-latticeBasisVector q k-x= -latticeBasisVector q k by abel]
    exact (moveGroup q).neg_mem (latticeBasis q k).property
  have hdp (k : MoveBasisIndex q) (x : Site d) :
      dist (embed x) (embed (x+latticeBasisVector q k))=‖embed (latticeBasisVector q k)‖ := by
    rw [dist_comm,dist_eq_norm,← embed_sub,add_sub_cancel_left]
  have hdm (k : MoveBasisIndex q) (x : Site d) :
      dist (embed x) (embed (x-latticeBasisVector q k))=‖embed (latticeBasisVector q k)‖ := by
    rw [dist_comm,dist_eq_norm,← embed_sub,show x-latticeBasisVector q k-x= -latticeBasisVector q k by abel,
      embed_neg,norm_neg]
  rcases h with h|h
  · left
    intro k x
    obtain ⟨p,hp⟩ := h x _ (hplus k x)
    obtain ⟨r,hr⟩ := h x _ (hminus k x)
    exact ⟨⟨p,fun opp n => (hp opp n).trans (by rw [hdp]; exact hb k)⟩,
      ⟨r,fun opp n => (hr opp n).trans (by rw [hdm]; exact hb k)⟩⟩
  · right
    intro k x
    obtain ⟨p,hp⟩ := h x _ (hplus k x)
    obtain ⟨r,hr⟩ := h x _ (hminus k x)
    exact ⟨⟨p,fun opp n => (hp opp n).trans (by rw [hdp]; exact hb k)⟩,
      ⟨r,fun opp n => (hr opp n).trans (by rw [hdm]; exact hb k)⟩⟩

end
end FiniteRange.Games
