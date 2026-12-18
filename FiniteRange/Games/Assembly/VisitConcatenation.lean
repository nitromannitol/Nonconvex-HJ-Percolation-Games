import FiniteRange.Games.Assembly.VisitPolicyCompactness
import FiniteRange.Games.VisitReflection
import FiniteRange.Games.DirectionChain

/-! S2. Concatenate bounded visits along nonnegative sums or signed
integer coefficients. The fixed player and its actual visiting policies
are retained. -/
namespace FiniteRange.Games
noncomputable section
variable {I J X : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [AddCommGroup X] [DecidableEq X]

namespace Game

omit [AddCommGroup X] in
theorem ForcesMinVisit.toMax {G : Game X I J} {rule : Rule} {x y : X} {C : ℝ}
    (h : G.reflect.ForcesMinVisit rule.reflect x y C) : G.ForcesMaxVisit rule x y C := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.reflect,fun opp n => ?_⟩
  rw [← (G.visitGame y).policyPayoff_truncate]
  have hh := G.visit_policy_reflect rule y n p.reflect opp x
  rw [MinPolicy.reflect_reflect] at hh
  rw [← hh,(G.reflect.visitGame y).policyPayoff_truncate]
  exact hp opp.reflect n

theorem minVisit_nsmul {G : Game X I J} {rule : Rule} (e : X) {C : ℝ}
    (h : ∀ x, G.MinVisitBound rule x (x+e) C) (n : ℕ) (x : X) :
    G.MinVisitBound rule x (x+n • e) (C*n) := by
  induction n with
  | zero => intro k; simp
  | succ n ih =>
    have hlast := h (x+n • e)
    have ht := MinVisitBound.trans G rule x _ _ ih hlast
    rw [Nat.cast_succ,mul_add,mul_one, succ_nsmul,← add_assoc]
    exact ht

theorem minVisit_zsmul {G : Game X I J} {rule : Rule} (e : X) {C : ℝ}
    (hp : ∀ x, G.MinVisitBound rule x (x+e) C)
    (hm : ∀ x, G.MinVisitBound rule x (x-e) C) (n : ℤ) (x : X) :
    G.MinVisitBound rule x (x+n • e) (C*|(n:ℝ)|) := by
  cases n with
  | ofNat n =>
    change G.MinVisitBound rule x (x+(n:ℤ) • e) (C*|((n:ℤ):ℝ)|)
    simpa only [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),natCast_zsmul]
      using G.minVisit_nsmul e hp n x
  | negSucc n =>
    have hn := G.minVisit_nsmul (-e) (fun x => by simpa only [sub_eq_add_neg] using hm x) (n+1) x
    have hcast : |((Int.negSucc n:ℤ):ℝ)|=((n+1:ℕ):ℝ) := by
      rw [Int.cast_negSucc,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
    simpa only [negSucc_zsmul,hcast,smul_neg] using hn

theorem minVisit_sum {G : Game X I J} {rule : Rule} {K : Type*} [Fintype K]
    (e : K→X) (m : K→ℤ) {C : ℝ}
    (hp : ∀ k x, G.MinVisitBound rule x (x+e k) C)
    (hm : ∀ k x, G.MinVisitBound rule x (x-e k) C) (x : X) :
    G.MinVisitBound rule x (x+∑ k, m k • e k) (C*∑ k, |(m k:ℝ)|) := by
  classical
  have h (s : Finset K) :
      G.MinVisitBound rule x (x+∑ k∈s, m k • e k) (C*∑ k∈s, |(m k:ℝ)|) := by
    induction s using Finset.induction_on with
    | empty => intro n; simp
    | @insert k s hk ih =>
      have hn := G.minVisit_zsmul (e k) (hp k) (hm k) (m k) (x+∑ j∈s, m j • e j)
      have ht := MinVisitBound.trans G rule x _ _ ih hn
      rw [Finset.sum_insert hk,Finset.sum_insert hk,mul_add]
      rw [show x+(m k • e k+∑ j∈s, m j • e j)=
        (x+∑ j∈s, m j • e j)+m k • e k by abel,add_comm (C*|(m k:ℝ)|)]
      exact ht
  exact h Finset.univ

theorem minVisit_nonnegative_sum {G : Game X I J} {rule : Rule} {K : Type*} [Fintype K]
    (e : K→X) (m : K→ℕ) {C : ℝ}
    (hp : ∀ k x, G.MinVisitBound rule x (x+e k) C) (x : X) :
    G.MinVisitBound rule x (x+directionSum e m) (C*∑ k, (m k:ℝ)) := by
  classical
  have h (s : Finset K) :
      G.MinVisitBound rule x (x+∑ k∈s, m k • e k) (C*∑ k∈s, (m k:ℝ)) := by
    induction s using Finset.induction_on with
    | empty => intro n; simp
    | @insert k s hk ih =>
      have hn := G.minVisit_nsmul (e k) (hp k) (m k) (x+∑ j∈s, m j • e j)
      have ht := MinVisitBound.trans G rule x _ _ ih hn
      rw [Finset.sum_insert hk,Finset.sum_insert hk,mul_add]
      rw [show x+(m k • e k+∑ j∈s, m j • e j)=
        (x+∑ j∈s, m j • e j)+m k • e k by abel,add_comm (C*(m k:ℝ))]
      exact ht
  exact h Finset.univ

end Game
end
end FiniteRange.Games
