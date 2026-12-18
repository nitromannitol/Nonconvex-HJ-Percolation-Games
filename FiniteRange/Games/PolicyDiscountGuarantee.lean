import FiniteRange.Games.PolicyPrefix
import FiniteRange.Games.AveragePolicies

/-! L7: the same infinite policies that control expected prefix averages
control the corresponding limiting discounts against all opponents.
A bounded prefix error contributes at most its size times the rate. -/

open Filter Topology

namespace FiniteRange.Games

noncomputable section

theorem weighted_linear_prefix_sum (h : ℝ) {rate : ℝ} (hr : 0<rate) (hr' : rate≤1) :
    rate^2*∑' k : ℕ,(1-rate)^k*(h*(k+1))=h := by
  have hconst : ∀ k : ℕ, |(fun _ : ℕ => h) k|≤|h| := fun _ => le_rfl
  have hmixture := discount_prefix_identity (fun _ : ℕ => h) (abs_nonneg h) hconst hr hr'
  have he (k : ℕ) : prefixTotal (fun _ : ℕ => h) (k+1)=h*(k+1) := by
    simp [prefixTotal]
    ring
  simp_rw [he] at hmixture
  rw [← hmixture,tsum_mul_right,tsum_geometric_of_lt_one (sub_nonneg.mpr hr') (by linarith : (1:ℝ)-rate<1)]
  field_simp [ne_of_gt hr] <;> ring

namespace Game

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

theorem policy_prefix_affine_lower (rule : Rule) {M h rate K : ℝ} (hM : 0≤M)
    (hb : ∀ x i j, |G.reward x i j|≤M) (hr : 0<rate) (hr' : rate≤1)
    (max : MaxPolicy I J) (min : MinPolicy I J) (x : X)
    (hl : ∀ n : ℕ, h*n-K≤G.policyPayoff rule 1 1 n max min x) :
    h-K*rate≤G.infinitePolicyPayoff rule rate max min x := by
  let s := 1-rate
  have hs : 0≤s := sub_nonneg.mpr hr'
  have hs' : s<1 := by dsimp [s]; linarith
  have hgeom := summable_geometric_of_lt_one hs hs'
  have hpoly : Summable (fun k : ℕ => (k:ℝ)*s^k) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_of_nonneg hs])
  have hsum : Summable (fun k : ℕ => s^k*(h*(k+1))) := by
    have he : (fun k : ℕ => s^k*(h*(k+1)))=(fun k : ℕ => h*((k:ℝ)*s^k+s^k)) := by
      funext k; ring
    rw [he]
    exact (hpoly.add hgeom).mul_left h
  have hK := hgeom.mul_right K
  have hP : Summable (fun k : ℕ => s^k*G.policyPayoff rule 1 1 (k+1) max min x) := by
    apply ((hpoly.add hgeom).mul_left M).of_norm_bounded
    intro k
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hs k)]
    have hh := G.policyPayoff_bound rule (M := M) zero_le_one zero_le_one hM hb (k+1) max min x
    simp only [weightMass_one,one_mul,Nat.cast_succ] at hh
    nlinarith [mul_le_mul_of_nonneg_left hh (pow_nonneg hs k)]
  have hle (k : ℕ) : s^k*(h*(k+1))-s^k*K≤s^k*G.policyPayoff rule 1 1 (k+1) max min x := by
    have h := mul_le_mul_of_nonneg_left (hl (k+1)) (pow_nonneg hs k)
    push_cast at h
    linarith
  have hsumBound := (hsum.sub hK).tsum_le_tsum hle hP
  rw [infinitePolicyPayoff_prefix G rule hM hb hr hr']
  change h-K*rate≤rate^2*∑' k : ℕ,s^k*G.policyPayoff rule 1 1 (k+1) max min x
  apply (show h-K*rate=rate^2*(∑' k : ℕ, (s^k*(h*(k+1))-s^k*K)) by
    rw [hsum.tsum_sub hK,mul_sub,weighted_linear_prefix_sum h hr hr',tsum_mul_right,tsum_geometric_of_lt_one hs hs']
    dsimp [s]
    field_simp [ne_of_gt hr] <;> ring).le.trans (mul_le_mul_of_nonneg_left hsumBound (sq_nonneg rate))

theorem policy_prefix_affine_upper (rule : Rule) {M h rate K : ℝ} (hM : 0≤M)
    (hb : ∀ x i j, |G.reward x i j|≤M) (hr : 0<rate) (hr' : rate≤1)
    (max : MaxPolicy I J) (min : MinPolicy I J) (x : X)
    (hl : ∀ n : ℕ, G.policyPayoff rule 1 1 n max min x≤h*n+K) :
    G.infinitePolicyPayoff rule rate max min x≤h+K*rate := by
  let s := 1-rate
  have hs : 0≤s := sub_nonneg.mpr hr'
  have hs' : s<1 := by dsimp [s]; linarith
  have hgeom := summable_geometric_of_lt_one hs hs'
  have hpoly : Summable (fun k : ℕ => (k:ℝ)*s^k) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_of_nonneg hs])
  have hsum : Summable (fun k : ℕ => s^k*(h*(k+1))) := by
    have he : (fun k : ℕ => s^k*(h*(k+1)))=(fun k : ℕ => h*((k:ℝ)*s^k+s^k)) := by
      funext k; ring
    rw [he]
    exact (hpoly.add hgeom).mul_left h
  have hK := hgeom.mul_right K
  have hP : Summable (fun k : ℕ => s^k*G.policyPayoff rule 1 1 (k+1) max min x) := by
    apply ((hpoly.add hgeom).mul_left M).of_norm_bounded
    intro k
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hs k)]
    have hh := G.policyPayoff_bound rule (M := M) zero_le_one zero_le_one hM hb (k+1) max min x
    simp only [weightMass_one,one_mul,Nat.cast_succ] at hh
    nlinarith [mul_le_mul_of_nonneg_left hh (pow_nonneg hs k)]
  have hle (k : ℕ) : s^k*G.policyPayoff rule 1 1 (k+1) max min x≤s^k*(h*(k+1))+s^k*K := by
    have h := mul_le_mul_of_nonneg_left (hl (k+1)) (pow_nonneg hs k)
    push_cast at h
    linarith
  have hsumBound := hP.tsum_le_tsum hle (hsum.add hK)
  rw [infinitePolicyPayoff_prefix G rule hM hb hr hr']
  change rate^2*∑' k : ℕ,s^k*G.policyPayoff rule 1 1 (k+1) max min x≤h+K*rate
  apply (mul_le_mul_of_nonneg_left hsumBound (sq_nonneg rate)).trans_eq
  rw [hsum.tsum_add hK,mul_add,weighted_linear_prefix_sum h hr hr',tsum_mul_right,tsum_geometric_of_lt_one hs hs']
  dsimp [s]
  field_simp [ne_of_gt hr] <;> ring

variable [PseudoMetricSpace X]

theorem average_and_discount_policies (rule : Rule) {M h D : ℝ} (hM : 0≤M) (hh : |h|≤M)
    (hD : ∀ x i j, dist (G.next x i j) x≤D) (hb : ∀ x i j, |G.reward x i j|≤M)
    (origin : X)
    (hlim : ∀ A≥0, ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ x, dist x origin≤A*n →
      |G.average rule n x-h|≤ε) :
    ∃ max : MaxPolicy I J, ∃ min : MinPolicy I J, ∀ δ>0, ∃ N : ℕ, ∃ rate₀>0,
      (∀ n≥N, (∀ op : MinPolicy I J, h-δ≤G.policyPayoff rule 1 1 n max op origin/n)∧
        (∀ op : MaxPolicy I J, G.policyPayoff rule 1 1 n op min origin/n≤h+δ)) ∧
      ∀ rate, 0<rate → rate≤1 → rate≤rate₀ →
        (∀ op : MinPolicy I J, h-δ≤G.infinitePolicyPayoff rule rate max op origin)∧
        (∀ op : MaxPolicy I J, G.infinitePolicyPayoff rule rate op min origin≤h+δ) := by
  obtain ⟨max,min,hpol⟩ := G.average_policy_guarantees rule hM hh hD hb origin hlim
  refine ⟨max,min,?_⟩
  intro δ hδ
  obtain ⟨N,hN⟩ := hpol (δ/2) (by positivity)
  let K : ℝ := 2*M*N
  have hK : 0≤K := by dsimp [K]; positivity
  refine ⟨N,δ/(2*(K+1)),by positivity,?_,?_⟩
  · intro n hn
    exact ⟨fun op => (show h-δ≤h-δ/2 by linarith).trans ((hN n hn).1 op),
      fun op => ((hN n hn).2 op).trans (by linarith)⟩
  · intro rate hr hr' hr₀
    have hrate : K*rate≤δ/2 := by
      have h := (le_div_iff₀ (by positivity : 0<2*(K+1))).mp hr₀
      nlinarith
    constructor
    · intro op
      have hlow (n : ℕ) : (h-δ/2)*n-K≤G.policyPayoff rule 1 1 n max op origin := by
        by_cases hn : N≤n
        · by_cases hzero : n=0
          · simp [hzero,policyPayoff,hK]
          · have hnR : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
            linarith [(le_div_iff₀ hnR).mp ((hN n hn).1 op)]
        · have h := (abs_le.mp (G.policyPayoff_bound rule zero_le_one zero_le_one hM hb n max op origin)).1
          simp only [one_mul,weightMass_one] at h
          have hn' : (n:ℝ)≤N := by exact_mod_cast (le_of_not_ge hn)
          dsimp [K]
          nlinarith [(abs_le.mp hh).2,mul_le_mul_of_nonneg_right (abs_le.mp hh).2 (Nat.cast_nonneg (α := ℝ) n),
            mul_le_mul_of_nonneg_left hn' (show 0≤2*M by positivity)]
      have h := G.policy_prefix_affine_lower rule hM hb hr hr' max op origin hlow
      linarith
    · intro op
      have hhigh (n : ℕ) : G.policyPayoff rule 1 1 n op min origin≤(h+δ/2)*n+K := by
        by_cases hn : N≤n
        · by_cases hzero : n=0
          · simp [hzero,policyPayoff,hK]
          · have hnR : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
            linarith [(div_le_iff₀ hnR).mp ((hN n hn).2 op)]
        · have h := (abs_le.mp (G.policyPayoff_bound rule zero_le_one zero_le_one hM hb n op min origin)).2
          simp only [one_mul,weightMass_one] at h
          have hn' : (n:ℝ)≤N := by exact_mod_cast (le_of_not_ge hn)
          dsimp [K]
          nlinarith [mul_le_mul_of_nonneg_right (abs_le.mp hh).1 (Nat.cast_nonneg (α := ℝ) n),
            mul_le_mul_of_nonneg_left hn' (show 0≤2*M by positivity)]
      have h := G.policy_prefix_affine_upper rule hM hb hr hr' op min origin hhigh
      linarith

end Game
end
end FiniteRange.Games
