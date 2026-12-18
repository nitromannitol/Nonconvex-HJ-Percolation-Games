import FiniteRange.Games.PolicyPotential

/-! L7: proportional-ball horizon convergence produces one observed
policy for each player, independent of the requested tolerance and
opponent. Expected prefix averages satisfy uniform asymptotic one-sided
guarantees, and fixed-order play has the same pathwise guarantees. -/

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

theorem boundaryError_sum {M ε : ℝ} (hM : 0≤M) (hε : 0≤ε) (T n : ℕ) :
    (∑ k∈Finset.range n, boundaryError M ε T k)≤2*M*(T+2)*T+2*ε*(n+1) := by
  classical
  let f := fun k : ℕ => if k<T then 2*M*(T+2) else 0
  let w := fun k : ℕ => if policyRemaining k=1 then (k:ℝ)+2 else 0
  have hpoint (k : ℕ) : boundaryError M ε T k≤f k+ε*w k := by
    by_cases he : policyRemaining k=1
    · by_cases ht : T≤k+1
      · simp [boundaryError,he,ht,f,w]
        split <;> positivity
      · have hk : k<T := by omega
        have hkr : (k:ℝ)≤T := by exact_mod_cast hk.le
        simp [boundaryError,he,ht,f,w,hk]
        nlinarith [mul_le_mul_of_nonneg_left hkr (show 0≤2*M by positivity),
          mul_nonneg hε (show 0≤(k:ℝ)+2 by positivity)]
    · simp [boundaryError,he,f,w]
      split <;> positivity
  have hf : ∑ k∈Finset.range n, f k≤2*M*(T+2)*T := by
    dsimp [f]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul]
    have hcard : ((Finset.range n).filter (fun k => k<T)).card≤T := by
      calc
        _ ≤ (Finset.range T).card := Finset.card_le_card fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        _ = T := Finset.card_range _
    have hcard' : (((Finset.range n).filter (fun k => k<T)).card:ℝ)≤T := by exact_mod_cast hcard
    nlinarith [mul_le_mul_of_nonneg_right hcard' (show 0≤2*M*(T+2) by positivity)]
  have hw : (∑ k∈Finset.range n, w k)≤2*(n+1:ℕ) := policyBoundary_sum_le n
  calc
    _ ≤ ∑ k∈Finset.range n, (f k+ε*w k) := Finset.sum_le_sum (fun k _ => hpoint k)
    _ = (∑ k∈Finset.range n, f k)+ε*∑ k∈Finset.range n, w k := by rw [Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ _ := by push_cast at hw; nlinarith [mul_le_mul_of_nonneg_left hw hε]

/-- The same two deterministic policies work for every tolerance and
every opposing policy. The onset for each tolerance is uniform over
opponents because all local bounds use reachable proportional balls. -/
theorem average_policy_guarantees (rule : Rule) {M h D : ℝ} (hM : 0≤M) (hh : |h|≤M)
    (hD : ∀ x i j, dist (G.next x i j) x≤D) (hpay : ∀ x i j, |G.reward x i j|≤M)
    (origin : X)
    (hlim : ∀ A≥0, ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ x, dist x origin≤A*n →
      |G.average rule n x-h|≤ε) :
    ∃ max : MaxPolicy I J, ∃ min : MinPolicy I J, ∀ δ>0, ∃ N : ℕ, ∀ n≥N,
      (∀ op : MinPolicy I J, h-δ≤G.policyPayoff rule 1 1 n max op origin/n)∧
      (∀ op : MaxPolicy I J, G.policyPayoff rule 1 1 n op min origin/n≤h+δ) := by
  let F := G.blockPotential rule h
  refine ⟨G.timedMax F 0 origin,G.timedMin F 0 origin,?_⟩
  intro δ hδ
  let ε := δ/12
  have hε : 0<ε := by dsimp [ε]; positivity
  have hD₀ : 0≤D := dist_nonneg.trans (hD origin (Classical.choice inferInstance) (Classical.choice inferInstance))
  obtain ⟨T,hT⟩ := G.blockPotential_sublinear rule hM hh hD₀ hpay origin hlim hε
  let err := boundaryError M ε T
  have hstep₁ (t : ℕ) (x : X) (hx : dist x origin≤D*t) :
      h+F t x-err t≤G.T rule (F (t+1)) x :=
    (G.blockPotential_step rule hM hh hD hpay origin T hT t x hx).1
  have hstep₂ (t : ℕ) (x : X) (hx : dist x origin≤D*t) :
      G.T rule (F (t+1)) x≤h+F t x+err t :=
    (G.blockPotential_step rule hM hh hD hpay origin T hT t x hx).2
  have hF0 : |F 0 origin|≤2*M := by simpa using G.blockPotential_bound rule hM hh hpay 0 origin
  let A := 2*M+2*M*(T+2)*T
  obtain ⟨K,hK⟩ := exists_nat_gt (2*A/δ)
  refine ⟨max (max T K) 1,?_⟩
  intro n hn
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hN : T≤n := by omega
  have hEn (y : X) (hy : dist y origin≤D*(0+n:ℕ)) : |F (0+n) y|≤ε*(n+1) := by
    simpa using hT n hN y (by simpa using hy)
  have hsum : ∑ k∈Finset.range n, err (0+k)≤2*M*(T+2)*T+2*ε*(n+1) := by
    simpa only [zero_add] using boundaryError_sum hM hε.le T n
  have hA : A≤δ*n/2 := by
    have hKN : (K:ℝ)≤n := by exact_mod_cast (show K≤n by omega)
    have h := (div_lt_iff₀ hδ).mp (hK.trans_le hKN)
    linarith
  have hεn : 3*ε*(n+1)≤δ*n/2 := by
    have h : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    dsimp [ε]
    nlinarith
  have herror : 2*M+ε*(n+1)+(∑ k∈Finset.range n, err (0+k))≤δ*n := by
    dsimp [A] at hA
    linarith
  constructor
  · intro op
    have hmax := G.timedMax_guarantee rule F err h origin hD hstep₁ n 0 origin
      (by simp) (ε*(n+1)) (fun y hy => (abs_le.mp (hEn y hy)).2) op
    have h := (abs_le.mp hF0).1
    apply (le_div_iff₀ hn').mpr
    linarith
  · intro op
    have hmin := G.timedMin_guarantee rule F err h origin hD hstep₂ n 0 origin
      (by simp) (ε*(n+1)) (fun y hy => (abs_le.mp (hEn y hy)).1) op
    have h := (abs_le.mp hF0).2
    apply (div_le_iff₀ hn').mpr
    linarith

end Game
end
end FiniteRange.Games
