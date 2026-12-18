import FiniteRange.Games.Policy

/-! S1: actual infinite discounted payoffs and optimal stationary policies
against every observed-history policy, for all three orders. -/

open Filter Topology

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

def policyPayoff (rule : Rule) (a b : ℝ) : ℕ → MaxPolicy I J → MinPolicy I J → X → ℝ
  | 0, _, _, _ => 0
  | n+1, max, min, x =>
    let i := max.first []
    let j := min.first []
    let j' := min.answer [] i
    let i' := max.answer [] j
    let v₁ := a*G.reward x i j'+b*policyPayoff rule a b n
      (max.after (true,i,j')) (min.after (true,i,j')) (G.next x i j')
    let v₂ := a*G.reward x i' j+b*policyPayoff rule a b n
      (max.after (false,i',j)) (min.after (false,i',j)) (G.next x i' j)
    match rule with
    | .maxFirst => v₁
    | .minFirst => v₂
    | .fair => (v₁+v₂)/2

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem policyPayoff_truncate (rule : Rule) (a b : ℝ) (n : ℕ)
    (max : MaxPolicy I J) (min : MinPolicy I J) (x : X) :
    G.policyPayoff rule a b n max min x =
      G.planPayoff rule a b n (max.truncate n) (min.truncate n) x := by
  induction n generalizing max min x with
  | zero => rfl
  | succ n ih =>
    cases rule <;> simp only [policyPayoff,MaxPolicy.truncate,MinPolicy.truncate,planPayoff,ih]

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem policyPayoff_bound (rule : Rule) {a b M : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (_hM : 0 ≤ M)
    (hpay : ∀ x i j, |G.reward x i j| ≤ M) (n : ℕ)
    (max : MaxPolicy I J) (min : MinPolicy I J) (x : X) :
    |G.policyPayoff rule a b n max min x| ≤ a*M*weightMass b n := by
  induction n generalizing max min x with
  | zero => simp [policyPayoff,weightMass]
  | succ n ih =>
    have hbranch (i : I) (j : J) (r : Bool) :
        |a*G.reward x i j+b*G.policyPayoff rule a b n
          (max.after (r,i,j)) (min.after (r,i,j)) (G.next x i j)| ≤
          a*M*weightMass b (n+1) := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb,weightMass]
      have h₁ := mul_le_mul_of_nonneg_left (hpay x i j) ha
      have h₂ := mul_le_mul_of_nonneg_left (ih (max.after (r,i,j)) (min.after (r,i,j)) (G.next x i j)) hb
      calc
        _ ≤ a*M+b*(a*M*weightMass b n) := add_le_add h₁ h₂
        _ = _ := by ring
    cases rule
    · exact hbranch _ _ true
    · exact hbranch _ _ false
    · simp only [policyPayoff,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      have h₁ := hbranch (max.first []) (min.answer [] (max.first [])) true
      have h₂ := hbranch (max.answer [] (min.first [])) (min.first []) false
      exact (abs_add_le _ _).trans (by linarith)

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem policyPayoff_tail (rule : Rule) {rate M : ℝ} (hr : 0 < rate) (hr' : rate ≤ 1)
    (hM : 0 ≤ M) (hpay : ∀ x i j, |G.reward x i j| ≤ M) (n m : ℕ)
    (max : MaxPolicy I J) (min : MinPolicy I J) (x : X) :
    |G.policyPayoff rule rate (1-rate) (n+m) max min x -
      G.policyPayoff rule rate (1-rate) n max min x| ≤ (1-rate)^n*M := by
  have hb := sub_nonneg.mpr hr'
  induction n generalizing max min x with
  | zero =>
    simp only [zero_add,policyPayoff,sub_zero,pow_zero,one_mul]
    have h := G.policyPayoff_bound rule hr.le hb hM hpay m max min x
    have hm := weightMass_discount rate m
    -- The initial prefix has total mass at most one.
    have hmass : rate*weightMass (1-rate) m = 1-(1-rate)^m := by
      exact hm
    calc
      _ ≤ rate*M*weightMass (1-rate) m := h
      _ = M*(1-(1-rate)^m) := by rw [← hmass]; ring
      _ ≤ M := by nlinarith [mul_nonneg hM (pow_nonneg hb m)]
  | succ n ih =>
    rw [Nat.succ_add]
    have hbranch (r : Bool) (i : I) (j : J) :
        |(rate*G.reward x i j+(1-rate)*G.policyPayoff rule rate (1-rate) (n+m)
          (max.after (r,i,j)) (min.after (r,i,j)) (G.next x i j)) -
         (rate*G.reward x i j+(1-rate)*G.policyPayoff rule rate (1-rate) n
          (max.after (r,i,j)) (min.after (r,i,j)) (G.next x i j))| ≤ (1-rate)^(n+1)*M := by
      rw [add_sub_add_left_eq_sub,← mul_sub_left_distrib,abs_mul,abs_of_nonneg hb,pow_succ]
      calc
        _ ≤ (1-rate)*((1-rate)^n*M) := mul_le_mul_of_nonneg_left (ih (max.after (r,i,j)) (min.after (r,i,j)) (G.next x i j)) hb
        _ = _ := by ring
    cases rule
    · exact hbranch true _ _
    · exact hbranch false _ _
    · simp only [policyPayoff]
      rw [div_sub_div_same,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      rw [show ∀ A B C D : ℝ, A+B-(C+D) = (A-C)+(B-D) by intros; ring]
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      have h₁ := hbranch true (max.first []) (min.answer [] (max.first []))
      have h₂ := hbranch false (max.answer [] (min.first [])) (min.first [])
      exact (abs_add_le _ _).trans (by linarith)

def infinitePolicyPayoff (rule : Rule) (rate : ℝ)
    (max : MaxPolicy I J) (min : MinPolicy I J) (x : X) : ℝ :=
  limUnder atTop (fun n => G.policyPayoff rule rate (1-rate) n max min x)

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem infinitePolicyPayoff_tendsto (rule : Rule) {rate M : ℝ} (hr : 0 < rate) (hr' : rate ≤ 1)
    (hM : 0 ≤ M) (hpay : ∀ x i j, |G.reward x i j| ≤ M)
    (max : MaxPolicy I J) (min : MinPolicy I J) (x : X) :
    Tendsto (fun n => G.policyPayoff rule rate (1-rate) n max min x) atTop
      (𝓝 (G.infinitePolicyPayoff rule rate max min x)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  have ht : Tendsto (fun n : ℕ => (1-rate)^n*M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr')
      (by linarith : 1-rate<1)).mul_const M
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 ε hε)
  refine ⟨N,fun n hn m hm => ?_⟩
  rcases le_total n m with hnm|hmn
  · rw [Real.dist_eq,abs_sub_comm,← Nat.add_sub_of_le hnm]
    exact (G.policyPayoff_tail rule hr hr' hM hpay n (m-n) max min x).trans_lt (hN n hn)
  · rw [Real.dist_eq,← Nat.add_sub_of_le hmn]
    exact (G.policyPayoff_tail rule hr hr' hM hpay m (n-m) max min x).trans_lt (hN m hm)

/-- Current site reconstructed from the publicly observable complete
history and the fixed dynamics. -/
def historySite (x : X) (h : History I J) : X :=
  h.foldl (fun z turn => G.next z turn.2.1 turn.2.2) x

def stationaryMax (a b : ℝ) (f : X → ℝ) (x : X) : MaxPolicy I J :=
  ⟨fun h => argmax (fun i => finiteMin (fun j =>
      a*G.reward (G.historySite x h) i j+b*f (G.next (G.historySite x h) i j))),
   fun h j => argmax (fun i =>
      a*G.reward (G.historySite x h) i j+b*f (G.next (G.historySite x h) i j))⟩

def stationaryMin (a b : ℝ) (f : X → ℝ) (x : X) : MinPolicy I J :=
  ⟨fun h => argmin (fun j => finiteMax (fun i =>
      a*G.reward (G.historySite x h) i j+b*f (G.next (G.historySite x h) i j))),
   fun h i => argmin (fun j =>
      a*G.reward (G.historySite x h) i j+b*f (G.next (G.historySite x h) i j))⟩

theorem stationaryMax_after (a b : ℝ) (f : X → ℝ) (x : X) (r : Bool) (i : I) (j : J) :
    (G.stationaryMax a b f x).after (r,i,j) = G.stationaryMax a b f (G.next x i j) := rfl

theorem stationaryMin_after (a b : ℝ) (f : X → ℝ) (x : X) (r : Bool) (i : I) (j : J) :
    (G.stationaryMin a b f x).after (r,i,j) = G.stationaryMin a b f (G.next x i j) := rfl

/-- A bounded Bellman fixed point yields a single stationary Max policy
with the stated guarantee at every finite truncation. -/
theorem stationaryMax_guarantee (rule : Rule) (a b : ℝ) (hb : 0 ≤ b)
    (f : X → ℝ) (hf : G.bellman rule a b f = f) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    (n : ℕ) (x : X) (opponent : MinPolicy I J) :
    f x-b^n*M ≤ G.policyPayoff rule a b n (G.stationaryMax a b f x) opponent x := by
  induction n generalizing x opponent with
  | zero =>
    simp only [pow_zero,one_mul,policyPayoff]
    linarith [(abs_le.mp (hM x)).2]
  | succ n ih =>
    let pay := fun i j => a*G.reward x i j+b*f (G.next x i j)
    let i₁ := argmax (fun i => finiteMin (pay i))
    let i₂ := argmax (fun i => pay i (opponent.first []))
    have h₁ : maxFirstValue pay ≤ pay i₁ (opponent.answer [] i₁) := finiteMin_le _ _
    have h₂ : minFirstValue pay ≤ pay i₂ (opponent.first []) := finiteMin_le _ _
    have hfix : matrixValue rule pay = f x := congrFun hf x
    have hbranch (r : Bool) (i : I) (j : J) :
        pay i j-b^(n+1)*M ≤ a*G.reward x i j+b*G.policyPayoff rule a b n
          (G.stationaryMax a b f (G.next x i j)) (opponent.after (r,i,j)) (G.next x i j) := by
      have h := mul_le_mul_of_nonneg_left (ih (G.next x i j) (opponent.after (r,i,j))) hb
      dsimp [pay]
      rw [pow_succ]
      linarith
    have hh₁ := hbranch true i₁ (opponent.answer [] i₁)
    have hh₂ := hbranch false i₂ (opponent.first [])
    have hs : (G.stationaryMax a b f x).first [] = i₁ := rfl
    have ht : (G.stationaryMax a b f x).answer [] (opponent.first []) = i₂ := rfl
    cases rule <;> simp only [policyPayoff,hs,ht,stationaryMax_after] <;>
      simp only [matrixValue] at hfix <;> linarith

theorem stationaryMin_guarantee (rule : Rule) (a b : ℝ) (hb : 0 ≤ b)
    (f : X → ℝ) (hf : G.bellman rule a b f = f) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    (n : ℕ) (x : X) (opponent : MaxPolicy I J) :
    G.policyPayoff rule a b n opponent (G.stationaryMin a b f x) x ≤ f x+b^n*M := by
  induction n generalizing x opponent with
  | zero =>
    simp only [pow_zero,one_mul,policyPayoff]
    linarith [(abs_le.mp (hM x)).1]
  | succ n ih =>
    let pay := fun i j => a*G.reward x i j+b*f (G.next x i j)
    let j₁ := argmin (fun j => pay (opponent.first []) j)
    let j₂ := argmin (fun j => finiteMax (fun i => pay i j))
    have h₁ : pay (opponent.first []) j₁ ≤ maxFirstValue pay :=
      le_finiteMax (fun i => finiteMin (pay i)) (opponent.first [])
    have h₂ : pay (opponent.answer [] j₂) j₂ ≤ minFirstValue pay :=
      le_finiteMax (fun i => pay i j₂) (opponent.answer [] j₂)
    have hfix : matrixValue rule pay = f x := congrFun hf x
    have hbranch (r : Bool) (i : I) (j : J) :
        a*G.reward x i j+b*G.policyPayoff rule a b n
          (opponent.after (r,i,j)) (G.stationaryMin a b f (G.next x i j)) (G.next x i j) ≤
          pay i j+b^(n+1)*M := by
      have h := mul_le_mul_of_nonneg_left (ih (G.next x i j) (opponent.after (r,i,j))) hb
      dsimp [pay]
      rw [pow_succ]
      linarith
    have hh₁ := hbranch true (opponent.first []) j₁
    have hh₂ := hbranch false (opponent.answer [] j₂) j₂
    have hs : (G.stationaryMin a b f x).first [] = j₂ := rfl
    have ht : (G.stationaryMin a b f x).answer [] (opponent.first []) = j₁ := rfl
    cases rule <;> simp only [policyPayoff,hs,ht,stationaryMin_after] <;>
      simp only [matrixValue] at hfix <;> linarith

theorem infinite_discount_game_value (rule : Rule) {rate M : ℝ} (hr : 0 < rate) (hr' : rate ≤ 1)
    (hM : 0 ≤ M) (hpay : ∀ x i j, |G.reward x i j| ≤ M) (x : X) :
    ∃ max : MaxPolicy I J, ∃ min : MinPolicy I J,
      (∀ opponent, G.discountValue rule rate x ≤ G.infinitePolicyPayoff rule rate max opponent x) ∧
      (∀ opponent, G.infinitePolicyPayoff rule rate opponent min x ≤ G.discountValue rule rate x) := by
  let f := G.discountValue rule rate
  let max := G.stationaryMax rate (1-rate) f x
  let min := G.stationaryMin rate (1-rate) f x
  have hf := G.discountValue_fixedPoint rule hr hr' hM hpay
  have hbound := G.discountValue_bound rule hr hr' hM hpay
  have ht : Tendsto (fun n : ℕ => (1-rate)^n*M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr')
      (by linarith : 1-rate<1)).mul_const M
  refine ⟨max,min,?_,?_⟩
  · intro opp
    have h := G.stationaryMax_guarantee rule rate (1-rate) (sub_nonneg.mpr hr') f hf hbound
    have hlim := (tendsto_const_nhds (x := f x)).sub ht
    have h' := le_of_tendsto_of_tendsto' hlim
      (G.infinitePolicyPayoff_tendsto rule hr hr' hM hpay max opp x) (fun n => h n x opp)
    simpa [f] using h'
  · intro opp
    have h := G.stationaryMin_guarantee rule rate (1-rate) (sub_nonneg.mpr hr') f hf hbound
    have hlim := (tendsto_const_nhds (x := f x)).add ht
    have h' := le_of_tendsto_of_tendsto'
      (G.infinitePolicyPayoff_tendsto rule hr hr' hM hpay opp min x) hlim (fun n => h n x opp)
    simpa [f] using h'

end Game
end
end FiniteRange.Games
