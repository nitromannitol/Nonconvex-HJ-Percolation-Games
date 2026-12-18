import FiniteRange.Games.DiscountPolicy
import FiniteRange.Games.Prefix

/-! L7: for any pair of actual observed-history policies, the difference
of successive expected prefix totals is the expected next-turn payment.
The policy's normalized discount is their geometric sum. -/

open Filter Topology

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

def policyIncrement (rule : Rule) (a b : ℝ) (max : MaxPolicy I J) (min : MinPolicy I J) (x : X) (n : ℕ) : ℝ :=
  G.policyPayoff rule a b (n+1) max min x-G.policyPayoff rule a b n max min x

def expectedTurn (rule : Rule) (max : MaxPolicy I J) (min : MinPolicy I J) (x : X) (n : ℕ) : ℝ :=
  G.policyIncrement rule 1 1 max min x n

theorem policyIncrement_succ (rule : Rule) (a b : ℝ) (max : MaxPolicy I J) (min : MinPolicy I J) (x : X) (n : ℕ) :
    G.policyIncrement rule a b max min x (n+1)=
      let i := max.first []
      let j := min.first []
      let j' := min.answer [] i
      let i' := max.answer [] j
      let L := b*G.policyIncrement rule a b (max.after (true,i,j')) (min.after (true,i,j')) (G.next x i j') n
      let R := b*G.policyIncrement rule a b (max.after (false,i',j)) (min.after (false,i',j)) (G.next x i' j) n
      match rule with
      | .maxFirst => L
      | .minFirst => R
      | .fair => (L+R)/2 := by
  unfold policyIncrement
  cases rule <;> simp only [policyPayoff] <;> ring

theorem expectedTurn_bound (rule : Rule) {M : ℝ} (hb : ∀ x i j, |G.reward x i j|≤M)
    (max : MaxPolicy I J) (min : MinPolicy I J) (x : X) (n : ℕ) :
    |G.expectedTurn rule max min x n|≤M := by
  induction n generalizing max min x with
  | zero =>
    cases rule <;> simp only [expectedTurn,policyIncrement,policyPayoff,one_mul,mul_zero,add_zero,sub_zero]
    · exact hb _ _ _
    · exact hb _ _ _
    · rw [abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
      apply (div_le_iff₀ (by norm_num : 0<(2:ℝ))).mpr
      have h₁ := hb x (max.first []) (min.answer [] (max.first []))
      have h₂ := hb x (max.answer [] (min.first [])) (min.first [])
      exact (abs_add_le _ _).trans (by linarith)
  | succ n ih =>
    change |G.policyIncrement rule 1 1 max min x (n+1)|≤M
    rw [policyIncrement_succ]
    let i := max.first []
    let j := min.first []
    let j' := min.answer [] i
    let i' := max.answer [] j
    have h₁ := ih (max.after (true,i,j')) (min.after (true,i,j')) (G.next x i j')
    have h₂ := ih (max.after (false,i',j)) (min.after (false,i',j)) (G.next x i' j)
    cases rule <;> simp only [one_mul]
    · exact h₁
    · exact h₂
    · rw [abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
      apply (div_le_iff₀ (by norm_num : 0<(2:ℝ))).mpr
      exact (abs_add_le _ _).trans (by dsimp [expectedTurn] at h₁ h₂; linarith)

theorem expectedTurn_prefix (rule : Rule) (max : MaxPolicy I J) (min : MinPolicy I J) (x : X) (n : ℕ) :
    prefixTotal (G.expectedTurn rule max min x) n=G.policyPayoff rule 1 1 n max min x := by
  induction n with
  | zero => simp [policyPayoff]
  | succ n ih =>
    rw [prefixTotal_succ,ih]
    unfold expectedTurn policyIncrement
    ring

theorem policyPayoff_increment (rule : Rule) (a b : ℝ)
    (max : MaxPolicy I J) (min : MinPolicy I J) (x : X) (n : ℕ) :
    G.policyPayoff rule a b (n+1) max min x-G.policyPayoff rule a b n max min x=
      a*b^n*G.expectedTurn rule max min x n := by
  change G.policyIncrement rule a b max min x n=a*b^n*G.policyIncrement rule 1 1 max min x n
  induction n generalizing max min x with
  | zero =>
    cases rule <;> simp only [policyIncrement,policyPayoff,pow_zero,mul_one,one_mul,mul_zero,add_zero,sub_zero] <;> ring
  | succ n ih =>
    rw [policyIncrement_succ,policyIncrement_succ]
    cases rule <;> simp only [ih,one_mul,pow_succ] <;> ring

theorem policyPayoff_geometric (rule : Rule) (a b : ℝ)
    (max : MaxPolicy I J) (min : MinPolicy I J) (x : X) (n : ℕ) :
    G.policyPayoff rule a b n max min x=a*∑ k∈Finset.range n,b^k*G.expectedTurn rule max min x k := by
  induction n with
  | zero => simp [policyPayoff]
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,← ih]
    have h := G.policyPayoff_increment rule a b max min x n
    linarith

theorem infinitePolicyPayoff_prefix (rule : Rule) {M rate : ℝ} (hM : 0≤M)
    (hb : ∀ x i j, |G.reward x i j|≤M) (hr : 0<rate) (hr' : rate≤1)
    (max : MaxPolicy I J) (min : MinPolicy I J) (x : X) :
    G.infinitePolicyPayoff rule rate max min x=
      rate^2*∑' k : ℕ,(1-rate)^k*G.policyPayoff rule 1 1 (k+1) max min x := by
  let f := G.expectedTurn rule max min x
  have hf := G.expectedTurn_bound rule hb max min x
  have hs : Summable (fun k : ℕ => (1-rate)^k*f k) := by
    apply ((summable_geometric_of_lt_one (sub_nonneg.mpr hr') (by linarith : (1:ℝ)-rate<1)).mul_right M).of_norm_bounded
    intro k
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hr') _)]
    exact mul_le_mul_of_nonneg_left (hf k) (pow_nonneg (sub_nonneg.mpr hr') _)
  have h := G.infinitePolicyPayoff_tendsto rule hr hr' hM hb max min x
  have ht := hs.hasSum.tendsto_sum_nat.const_mul rate
  have he : G.infinitePolicyPayoff rule rate max min x=rate*∑' k : ℕ,(1-rate)^k*f k :=
    tendsto_nhds_unique h (ht.congr fun n => (G.policyPayoff_geometric rule rate (1-rate) max min x n).symm)
  rw [he,discount_prefix_identity f hM hf hr hr']
  congr 1
  apply tsum_congr
  intro k
  rw [G.expectedTurn_prefix]

end Game
end
end FiniteRange.Games
