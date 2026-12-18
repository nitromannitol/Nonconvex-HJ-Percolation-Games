import FiniteRange.Games.Assembly.VisitConcatenation
import FiniteRange.Games.Assembly.VisitResolvent
import FiniteRange.Games.RealMoveBasis

/-! S2. Different directions may use different steering players.
Concatenation of the resulting spatial inequalities gives the required
ordered comparison on every finite nonnegative sum of the directions. -/
namespace FiniteRange.Games
noncomputable section
variable {I J X K : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [AddCommGroup X] [DecidableEq X] [Fintype K]

omit [DecidableEq X] in
theorem directional_chain_bound (e : K→X) (m : K→ℕ) (F : X→ℝ) (x : X)
    (B : K→ℝ) (h : ∀ k y, F y-F (y+e k)≤B k) :
    F x-F (x+directionSum e m)≤∑ k, B k*m k := by
  have hr (k : K) (n : ℕ) (y : X) : F y-F (y+n • e k)≤B k*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul,← add_assoc,Nat.cast_succ,mul_add,mul_one]
      linarith only [ih,h k (y+n • e k)]
  simpa only [mul_zero,zero_add] using
    direction_chain e m F x 0 B (fun s k _ => by simpa only [zero_add] using hr k (m k) (directionPath e m x s))

namespace Game
variable (G : Game X I J) (rule : Rule) {M : ℝ}
    (hM : 0≤M) (hpay : ∀ x i j, |G.reward x i j|≤M)
    (e : K→X) (C : K→ℝ)
    (hv : ∀ k, (∀ x, G.ForcesMinVisit rule x (x+e k) (C k)) ∨
      (∀ x, G.ForcesMaxVisit rule (x+e k) x (C k)))
include hM hpay hv

theorem total_directional_visits (m : K→ℕ) (n : ℕ) (x : X) :
    G.total rule n x-G.total rule n (x+directionSum e m)≤
      ∑ k, (2*M*C k)*m k := by
  apply directional_chain_bound
  intro k y
  rcases hv k with h|h
  · exact G.total_steer_min_of_visit rule hM hpay y (y+e k) (C k) (Game.ForcesMinVisit.visitBound _ _ _ _ _ (h y)) n
  · exact G.total_steer_max_of_visit rule hM hpay (y+e k) y (C k) (Game.ForcesMinVisit.visitBound _ _ _ _ _ (Game.ForcesMaxVisit.reflect _ _ _ _ _ (h y))) n

theorem resolvent_directional_visits {δ : ℝ} (hδ : 0<δ) (m : K→ℕ) (x : X) :
    G.resolvent rule δ x-G.resolvent rule δ (x+directionSum e m)≤
      ∑ k, (2*M*C k)*m k := by
  apply directional_chain_bound
  intro k y
  rcases hv k with h|h
  · exact G.resolvent_steer_min_of_visit rule hδ hM hpay (Game.ForcesMinVisit.visitBound _ _ _ _ _ (h y))
  · exact G.resolvent_steer_max_of_visit rule hδ hM hpay (Game.ForcesMinVisit.visitBound _ _ _ _ _ (Game.ForcesMaxVisit.reflect _ _ _ _ _ (h y)))

end Game

variable {d : ℕ}

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
/-- Nonnegative generation of both signs of the integer basis gives
a linear cost bound on every lattice displacement. -/
theorem nonnegative_generator_representation (q : I→J→Site d) (e : K→Site d)
    (hp : ∀ k : MoveBasisIndex q, ∃ w : K→ℕ, directionSum e w=latticeBasisVector q k)
    (hm : ∀ k : MoveBasisIndex q, ∃ w : K→ℕ, directionSum e w= -latticeBasisVector q k) :
    ∃ C≥(0:ℝ), ∀ z : moveGroup q, ∃ m : K→ℕ,
      directionSum e m=z.val ∧ (∑ k, (m k:ℝ))≤C*‖embed z.val‖ := by
  classical
  choose w hw using hp
  choose v hv using hm
  obtain ⟨B,hB,hcoord⟩ := realMoveBasis_coordinate_bound q
  let W : ℝ := ∑ k : MoveBasisIndex q, ∑ a : K, ((w k a:ℝ)+(v k a:ℝ))
  have hW : 0≤W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨B*W,mul_nonneg hB hW,fun z => ?_⟩
  let r : MoveBasisIndex q→ℤ := fun k => (latticeBasis q).repr z k
  let p : MoveBasisIndex q→ℕ := fun k => (r k).toNat
  let n : MoveBasisIndex q→ℕ := fun k => (-r k).toNat
  let m := fun a : K => (∑ k, p k*w k a)+(∑ k, n k*v k a)
  refine ⟨m,?_,?_⟩
  · unfold m directionSum
    simp_rw [add_nsmul]
    rw [Finset.sum_add_distrib]
    change directionSum e (fun a => ∑ k, p k*w k a)+directionSum e (fun a => ∑ k, n k*v k a)=_
    rw [direction_sum_basis e (latticeBasisVector q) w hw p,
      direction_sum_basis e (fun k => -latticeBasisVector q k) v hv n,← Finset.sum_add_distrib]
    have hh (k : MoveBasisIndex q) :
        p k • latticeBasisVector q k+n k • (-latticeBasisVector q k)=r k • latticeBasisVector q k := by
      rw [smul_neg,← natCast_zsmul,← natCast_zsmul,← sub_zsmul]
      congr 1
      dsimp [p,n]
      omega
    simp_rw [hh]
    exact latticeBasisVector_sum q z
  · unfold m
    push_cast
    rw [Finset.sum_add_distrib]
    have hcomm : (∑ a : K, ∑ k : MoveBasisIndex q, (p k:ℝ)*(w k a:ℝ))+
        (∑ a : K, ∑ k : MoveBasisIndex q, (n k:ℝ)*(v k a:ℝ)) =
        (∑ k : MoveBasisIndex q, ∑ a : K, (p k:ℝ)*(w k a:ℝ))+
        (∑ k : MoveBasisIndex q, ∑ a : K, (n k:ℝ)*(v k a:ℝ)) := by
      congr 1 <;> exact Finset.sum_comm
    rw [hcomm,← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ k : MoveBasisIndex q, ∑ a : K, B*‖embed z.val‖*((w k a:ℝ)+(v k a:ℝ)) := by
        apply Finset.sum_le_sum
        intro k _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro a _
        have hpk : (p k:ℝ)≤|(r k:ℝ)| := by
          dsimp [p]
          exact_mod_cast (show ((r k).toNat:ℤ)≤|r k| by rw [Int.toNat_eq_max]; exact max_le (le_abs_self _) (abs_nonneg _))
        have hnk : (n k:ℝ)≤|(r k:ℝ)| := by
          dsimp [n]
          exact_mod_cast (show ((-r k).toNat:ℤ)≤|r k| by rw [Int.toNat_eq_max]; exact max_le (neg_le_abs _) (abs_nonneg _))
        have hr := hcoord z k
        have hp' := mul_le_mul_of_nonneg_right (hpk.trans hr) (Nat.cast_nonneg (α:=ℝ) (w k a))
        have hn' := mul_le_mul_of_nonneg_right (hnk.trans hr) (Nat.cast_nonneg (α:=ℝ) (v k a))
        linarith only [hp',hn']
      _ = _ := by simp_rw [← Finset.mul_sum]; dsimp [W]; ring

end
end FiniteRange.Games
