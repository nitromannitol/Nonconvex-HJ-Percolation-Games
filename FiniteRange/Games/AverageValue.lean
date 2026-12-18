import FiniteRange.Games.AveragePolicies
import Mathlib.Order.LiminfLimsup

/-! L7/G4: the asymptotic prefix criteria have a saddle value.
For fixed orders the expected payoff in policyPayoff is exactly
the deterministic realized payment, so these are the lower and upper
average-limit game values. -/

open Filter

namespace FiniteRange.Games

noncomputable section

theorem bounded_saddle_values {A B : Type*} [Nonempty A] [Nonempty B]
    (f : A → B → ℝ) (M h : ℝ) (hb : ∀ a b, |f a b|≤M)
    (a₀ : A) (b₀ : B) (ha : ∀ b, h≤f a₀ b) (hmin : ∀ a, f a b₀≤h) :
    (⨆ a, ⨅ b, f a b)=h ∧ (⨅ b, ⨆ a, f a b)=h := by
  have hB (a : A) : BddBelow (Set.range (f a)) := ⟨-M,by rintro _ ⟨b,rfl⟩; exact (abs_le.mp (hb a b)).1⟩
  have hA (b : B) : BddAbove (Set.range (fun a => f a b)) := ⟨M,by rintro _ ⟨a,rfl⟩; exact (abs_le.mp (hb a b)).2⟩
  have hba : BddAbove (Set.range fun a => ⨅ b,f a b) := ⟨h,fun x hx => by
    obtain ⟨a,rfl⟩ := hx
    exact (ciInf_le (hB a) b₀).trans (hmin a)⟩
  have hab : BddBelow (Set.range fun b => ⨆ a,f a b) := ⟨h,fun x hx => by
    obtain ⟨b,rfl⟩ := hx
    exact (ha b).trans (le_ciSup (hA b) a₀)⟩
  refine ⟨le_antisymm (ciSup_le (fun a => (ciInf_le (hB a) b₀).trans (hmin a)))
    ((le_ciInf ha).trans (le_ciSup hba a₀)),?_⟩
  exact le_antisymm ((ciInf_le hab b₀).trans (ciSup_le hmin))
    (le_ciInf fun b => (ha b).trans (le_ciSup (hA b) a₀))

namespace Game

variable {X I J : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

def policyAverage (rule : Rule) (max : MaxPolicy I J) (min : MinPolicy I J) (x : X) (n : ℕ) : ℝ :=
  G.policyPayoff rule 1 1 n max min x/n

theorem policyAverage_bound (rule : Rule) {M : ℝ} (hM : 0≤M)
    (hb : ∀ x i j, |G.reward x i j|≤M) (max : MaxPolicy I J) (min : MinPolicy I J)
    (x : X) (n : ℕ) : |G.policyAverage rule max min x n|≤M := by
  unfold policyAverage
  by_cases hn : n=0
  · simp [hn,hM]
  · have hn' : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [abs_div,abs_of_pos hn']
    apply (div_le_iff₀ hn').mpr
    simpa [weightMass_one] using G.policyPayoff_bound rule (M := M) zero_le_one zero_le_one hM hb n max min x

theorem average_limit_saddle (rule : Rule) {M h D : ℝ} (hM : 0≤M) (hh : |h|≤M)
    (hD : ∀ x i j, dist (G.next x i j) x≤D) (hpay : ∀ x i j, |G.reward x i j|≤M)
    (origin : X)
    (hlim : ∀ A≥0, ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ x, dist x origin≤A*n →
      |G.average rule n x-h|≤ε) :
    ∃ max : MaxPolicy I J, ∃ min : MinPolicy I J,
      (∀ op : MinPolicy I J, h≤liminf (G.policyAverage rule max op origin) atTop)∧
      (∀ op : MaxPolicy I J, limsup (G.policyAverage rule op min origin) atTop≤h) := by
  obtain ⟨max,min,hpol⟩ := G.average_policy_guarantees rule hM hh hD hpay origin hlim
  refine ⟨max,min,?_,?_⟩
  · intro op
    have hbound : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (G.policyAverage rule max op origin) :=
      isBoundedUnder_of_eventually_ge (a := -M) (Eventually.of_forall fun n =>
        (abs_le.mp (G.policyAverage_bound rule hM hpay max op origin n)).1)
    have hupper : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (G.policyAverage rule max op origin) :=
      isBoundedUnder_of_eventually_le (a := M) (Eventually.of_forall fun n =>
        (abs_le.mp (G.policyAverage_bound rule hM hpay max op origin n)).2)
    apply (le_liminf_iff hupper.isCoboundedUnder_ge hbound).mpr
    intro a ha
    obtain ⟨N,hN⟩ := hpol ((h-a)/2) (by linarith)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (show a<h-(h-a)/2 by linarith).trans_le ((hN n hn).1 op)
  · intro op
    have hbound : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (G.policyAverage rule op min origin) :=
      isBoundedUnder_of_eventually_le (a := M) (Eventually.of_forall fun n =>
        (abs_le.mp (G.policyAverage_bound rule hM hpay op min origin n)).2)
    have hlower : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (G.policyAverage rule op min origin) :=
      isBoundedUnder_of_eventually_ge (a := -M) (Eventually.of_forall fun n =>
        (abs_le.mp (G.policyAverage_bound rule hM hpay op min origin n)).1)
    apply (limsup_le_iff hlower.isCoboundedUnder_le hbound).mpr
    intro a ha
    obtain ⟨N,hN⟩ := hpol ((a-h)/2) (by linarith)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact ((hN n hn).2 op).trans_lt (by linarith)

theorem average_prefix_limit_values (rule : Rule) {M h D : ℝ} (hM : 0≤M) (hh : |h|≤M)
    (hD : ∀ x i j, dist (G.next x i j) x≤D) (hpay : ∀ x i j, |G.reward x i j|≤M)
    (origin : X)
    (hlim : ∀ A≥0, ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ x, dist x origin≤A*n →
      |G.average rule n x-h|≤ε) :
    ((⨆ max : MaxPolicy I J, ⨅ min : MinPolicy I J, liminf (G.policyAverage rule max min origin) atTop)=h ∧
      (⨅ min : MinPolicy I J, ⨆ max : MaxPolicy I J, liminf (G.policyAverage rule max min origin) atTop)=h) ∧
    ((⨆ max : MaxPolicy I J, ⨅ min : MinPolicy I J, limsup (G.policyAverage rule max min origin) atTop)=h ∧
      (⨅ min : MinPolicy I J, ⨆ max : MaxPolicy I J, limsup (G.policyAverage rule max min origin) atTop)=h) := by
  obtain ⟨max,min,hmax,hmin⟩ := G.average_limit_saddle rule hM hh hD hpay origin hlim
  let F := fun max min => G.policyAverage rule max min origin
  have hl (a : MaxPolicy I J) (b : MinPolicy I J) :
      (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (F a b) :=
    isBoundedUnder_of_eventually_ge (a := -M) (Eventually.of_forall fun n =>
      (abs_le.mp (G.policyAverage_bound rule hM hpay a b origin n)).1)
  have hu (a : MaxPolicy I J) (b : MinPolicy I J) :
      (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (F a b) :=
    isBoundedUnder_of_eventually_le (a := M) (Eventually.of_forall fun n =>
      (abs_le.mp (G.policyAverage_bound rule hM hpay a b origin n)).2)
  have hle (a : MaxPolicy I J) (b : MinPolicy I J) :
      liminf (F a b) atTop≤limsup (F a b) atTop := liminf_le_limsup (hu a b) (hl a b)
  have hb₁ (a : MaxPolicy I J) (b : MinPolicy I J) : |liminf (F a b) atTop|≤M := by
    apply abs_le.mpr
    exact ⟨le_liminf_of_le (hu a b).isCoboundedUnder_ge (Eventually.of_forall fun n => (abs_le.mp (G.policyAverage_bound rule hM hpay a b origin n)).1),
      (hle a b).trans (limsup_le_of_le (hl a b).isCoboundedUnder_le
        (Eventually.of_forall fun n => (abs_le.mp (G.policyAverage_bound rule hM hpay a b origin n)).2))⟩
  have hb₂ (a : MaxPolicy I J) (b : MinPolicy I J) : |limsup (F a b) atTop|≤M := by
    apply abs_le.mpr
    exact ⟨(le_liminf_of_le (hu a b).isCoboundedUnder_ge
      (Eventually.of_forall fun n => (abs_le.mp (G.policyAverage_bound rule hM hpay a b origin n)).1)).trans (hle a b),
      limsup_le_of_le (hl a b).isCoboundedUnder_le
        (Eventually.of_forall fun n => (abs_le.mp (G.policyAverage_bound rule hM hpay a b origin n)).2)⟩
  letI : Nonempty (MaxPolicy I J) := ⟨max⟩
  letI : Nonempty (MinPolicy I J) := ⟨min⟩
  exact ⟨bounded_saddle_values (fun a b => liminf (F a b) atTop) M h hb₁ max min hmax
      (fun a => (hle a min).trans (hmin a)),
    bounded_saddle_values (fun a b => limsup (F a b) atTop) M h hb₂ max min
      (fun b => (hmax b).trans (hle max b)) hmin⟩

end Game
end
end FiniteRange.Games
