import FiniteRange.Games.ShortNoise
import FiniteRange.Games.PolicyDiscountGuarantee

/-! L7: fourth-root blocks give a single pair of observed-history
policies that control actual fair-coin prefix averages almost surely
against each fixed opponent. The play event may depend on the opponent. -/

open MeasureTheory Filter Topology

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

theorem playTotal_potential (max : MaxPolicy I J) (min : MinPolicy I J) (x : X)
    (F : ℕ→X→ℝ) (n : ℕ) (ω : CoinPath) :
    ∑ k∈Finset.range n,(G.playReward max min x k ω+F (k+1) (G.playSite max min x (k+1) ω)-F k (G.playSite max min x k ω))=
      G.playTotal max min x n ω+F n (G.playSite max min x n ω)-F 0 x := by
  induction n with
  | zero => simp [playTotal,playSite,playHistory,historySite]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    simp [playTotal,Finset.sum_range_succ]
    ring

theorem shortBoundaryError_sum {M ε : ℝ} (hM : 0≤M) (hε : 0≤ε) (T n : ℕ) :
    ∑ k∈Finset.range n, shortBoundaryError M ε T k≤2*M*shortBlockLength T*T+2*ε*(n+1) := by
  classical
  let f : ℕ→ℝ := fun k => if k<T then 2*M*shortBlockLength T else 0
  let w : ℕ→ℝ := fun k => if shortRemaining k=1 then shortBlockLength (k+1) else 0
  have hpoint (k : ℕ) : shortBoundaryError M ε T k≤f k+ε*w k := by
    by_cases he : shortRemaining k=1
    · by_cases ht : T≤k+1
      · simp [shortBoundaryError,he,ht,f,w]
        split <;> positivity
      · have hk : k<T := by omega
        have hl : (shortBlockLength (k+1):ℝ)≤shortBlockLength T := by exact_mod_cast shortBlockLength_mono (show k+1≤T by omega)
        simp [shortBoundaryError,he,ht,f,w,hk]
        nlinarith [mul_le_mul_of_nonneg_left hl hM,mul_nonneg hε (Nat.cast_nonneg (α:=ℝ) (shortBlockLength (k+1)))]
    · simp [shortBoundaryError,he,f,w]
      split <;> positivity
  have hf : ∑ k∈Finset.range n, f k≤2*M*shortBlockLength T*T := by
    dsimp [f]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul]
    have hcard : ((Finset.range n).filter (fun k => k<T)).card≤T := by
      calc
        _ ≤ (Finset.range T).card := Finset.card_le_card fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        _ = T := Finset.card_range _
    have hc : (((Finset.range n).filter (fun k => k<T)).card:ℝ)≤T := by exact_mod_cast hcard
    nlinarith [mul_le_mul_of_nonneg_right hc (show 0≤2*M*shortBlockLength T by positivity)]
  have hw : ∑ k∈Finset.range n, w k≤2*(n+1:ℕ) := shortBoundary_sum_le n
  calc
    _ ≤ ∑ k∈Finset.range n,(f k+ε*w k) := Finset.sum_le_sum (fun k _ => hpoint k)
    _ = (∑ k∈Finset.range n,f k)+ε*∑ k∈Finset.range n,w k := by rw [Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ _ := by push_cast at hw; nlinarith [mul_le_mul_of_nonneg_left hw hε]

theorem shortPotential_small {M h : ℝ} (hM : 0≤M) (hh : |h|≤M)
    (hpay : ∀ x i j, |G.reward x i j|≤M) {ε : ℝ} (hε : 0<ε) :
    ∃ N : ℕ, ∀ n≥N, ∀ y, |G.shortPotential .fair h n y|≤ε*n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (8*M^2/ε^2)
  refine ⟨max N 1,fun n hn y => ?_⟩
  have hn' : (1:ℝ)≤n := by exact_mod_cast ((le_max_right N 1).trans hn)
  have hN' : (N:ℝ)≤n := by exact_mod_cast ((le_max_left N 1).trans hn)
  have hb : (shortBlockLength n:ℝ)^4≤(n:ℝ)+1 := by exact_mod_cast (shortBlockLength_bounds n).1
  have h1 : (1:ℝ)≤shortBlockLength n := by exact_mod_cast shortBlockLength_pos n
  have h₂ : (shortBlockLength n:ℝ)^2≤(n:ℝ)+1 := by nlinarith [mul_le_mul_of_nonneg_right (show 1≤(shortBlockLength n:ℝ)^2 by nlinarith) (sq_nonneg (shortBlockLength n:ℝ))]
  have h₃ : 8*M^2≤ε^2*n := by
    simpa only [mul_comm (ε^2) (n:ℝ)] using ((div_lt_iff₀ (sq_pos_of_pos hε)).mp (hN.trans_le hN')).le
  have h₄ : (2*M*shortBlockLength n)^2≤(ε*n)^2 := by
    have ha := mul_le_mul_of_nonneg_left h₂ (show 0≤4*M^2 by positivity)
    have hb := mul_le_mul_of_nonneg_right h₃ (show 0≤(n:ℝ) by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hn' (show 0≤4*M^2 by positivity)]
  exact (G.shortPotential_bound .fair hM hh hpay n y).trans (le_of_sq_le_sq h₄ (by positivity))

/-- Actual public-coin play, with one policy per player and a separate
almost-sure guarantee for every fixed opposing observed policy. -/
theorem fair_short_policies (origin : X) {M h D : ℝ} (hM : 0≤M) (hh : |h|≤M)
    (hD : ∀ x i j, dist (G.next x i j) x≤D) (hpay : ∀ x i j, |G.reward x i j|≤M)
    (hlim : ∀ ε>0, ∃ T : ℕ, ∀ t≥T, ∀ x, dist x origin≤D*t →
      |G.total .fair (shortBlockLength t) x-h*(shortBlockLength t)|≤ε*shortBlockLength t) :
    ∃ max : MaxPolicy I J, ∃ min : MinPolicy I J,
      (∀ op : MinPolicy I J, ∀ᵐ ω ∂fairCoinLaw, ∀ δ>0, ∃ N : ℕ, ∀ n≥N,
        h-δ≤G.playTotal max op origin n ω/n) ∧
      (∀ op : MaxPolicy I J, ∀ᵐ ω ∂fairCoinLaw, ∀ δ>0, ∃ N : ℕ, ∀ n≥N,
        G.playTotal op min origin n ω/n≤h+δ) := by
  let F := G.shortPotential .fair h
  let max := G.timedMax F 0 origin
  let min := G.timedMin F 0 origin
  refine ⟨max,min,?_,?_⟩
  · intro op
    filter_upwards [G.shortNoise_ae max op origin hM hh hpay] with ω hω δ hδ
    let ε := δ/8
    have hε : 0<ε := by dsimp [ε]; positivity
    obtain ⟨T,hT⟩ := hlim ε hε
    obtain ⟨T',hT'⟩ := G.shortPotential_small hM hh hpay hε
    obtain ⟨T'',hT''⟩ := hω ε hε
    let C := 2*M+2*M*shortBlockLength T*T
    obtain ⟨K,hK⟩ := exists_nat_gt (4*C/δ)
    refine ⟨Nat.max (Nat.max T' T'') (Nat.max K 1),fun n hn => ?_⟩
    have hnt : Nat.max T' T''≤n := (Nat.le_max_left _ _).trans hn
    have hnk : Nat.max K 1≤n := (Nat.le_max_right _ _).trans hn
    have hn1 : 1≤n := (Nat.le_max_right _ _).trans hnk
    have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n from Nat.zero_lt_one.trans_le hn1)
    have hC : C≤δ*n/4 := by
      have hKN : (K:ℝ)≤n := by exact_mod_cast ((Nat.le_max_left K 1).trans hnk)
      have h := (div_lt_iff₀ hδ).mp (hK.trans_le hKN)
      linarith
    have hF0 : |F 0 origin|≤2*M := by simpa [F,shortBlockLength] using G.shortPotential_bound .fair hM hh hpay 0 origin
    have hEn := hT' n ((Nat.le_max_left _ _).trans hnt) (G.playSite max op origin n ω)
    have hnoise := hT'' n ((Nat.le_max_right _ _).trans hnt)
    have hsum := shortBoundaryError_sum hM hε.le T n
    have hpoint (k : ℕ) : h-shortBoundaryError M ε T k+F k (G.playSite max op origin k ω)≤
        G.playPotentialMean max op origin F k (coinPrefix k ω) := by
      have hloc := G.shortPotential_step .fair hM hh hD hpay origin T hT k _
        (G.playSite_distance max op origin hD k ω)
      have hmean := G.playMean_max F origin op k ω
      linarith only [hloc.1,hmean]
    -- The previous potential is subtracted in each increment's telescope.
    have hstep (k : ℕ) : h-shortBoundaryError M ε T k+G.playNoise max op origin F k ω≤
      G.playReward max op origin k ω+F (k+1) (G.playSite max op origin (k+1) ω)-F k (G.playSite max op origin k ω) := by
      have h := G.playPotentialStep_eq max op origin F k ω
      unfold playNoise
      linarith only [hpoint k,h]
    have htel := G.playTotal_potential max op origin F n ω
    have hlo := Finset.sum_le_sum (fun k (_ : k∈Finset.range n) => hstep k)
    rw [htel,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hlo
    apply (le_div_iff₀ hn').mpr
    have h1 : (1:ℝ)≤n := by exact_mod_cast hn1
    change |F n (G.playSite max op origin n ω)|≤ε*n at hEn
    change |∑ k∈Finset.range n, G.playNoise max op origin F k ω|≤ε*n at hnoise
    dsimp [C] at hC
    dsimp [ε] at hsum hEn hnoise hlo
    linarith only [hlo,hC,h1,hsum,(abs_le.mp hF0).1,(abs_le.mp hEn).2,(abs_le.mp hnoise).1,
      mul_le_mul_of_nonneg_left h1 hδ.le]
  · intro op
    filter_upwards [G.shortNoise_ae op min origin hM hh hpay] with ω hω δ hδ
    let ε := δ/8
    have hε : 0<ε := by dsimp [ε]; positivity
    obtain ⟨T,hT⟩ := hlim ε hε
    obtain ⟨T',hT'⟩ := G.shortPotential_small hM hh hpay hε
    obtain ⟨T'',hT''⟩ := hω ε hε
    let C := 2*M+2*M*shortBlockLength T*T
    obtain ⟨K,hK⟩ := exists_nat_gt (4*C/δ)
    refine ⟨Nat.max (Nat.max T' T'') (Nat.max K 1),fun n hn => ?_⟩
    have hnt : Nat.max T' T''≤n := (Nat.le_max_left _ _).trans hn
    have hnk : Nat.max K 1≤n := (Nat.le_max_right _ _).trans hn
    have hn1 : 1≤n := (Nat.le_max_right _ _).trans hnk
    have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n from Nat.zero_lt_one.trans_le hn1)
    have hC : C≤δ*n/4 := by
      have hKN : (K:ℝ)≤n := by exact_mod_cast ((Nat.le_max_left K 1).trans hnk)
      have h := (div_lt_iff₀ hδ).mp (hK.trans_le hKN)
      linarith
    have hF0 : |F 0 origin|≤2*M := by simpa [F,shortBlockLength] using G.shortPotential_bound .fair hM hh hpay 0 origin
    have hEn := hT' n ((Nat.le_max_left _ _).trans hnt) (G.playSite op min origin n ω)
    have hnoise := hT'' n ((Nat.le_max_right _ _).trans hnt)
    have hsum := shortBoundaryError_sum hM hε.le T n
    have hpoint (k : ℕ) : G.playPotentialMean op min origin F k (coinPrefix k ω)≤
      h+shortBoundaryError M ε T k+F k (G.playSite op min origin k ω) := by
      have hloc := G.shortPotential_step .fair hM hh hD hpay origin T hT k _
        (G.playSite_distance op min origin hD k ω)
      have hmean := G.playMean_min F origin op k ω
      linarith only [hloc.2,hmean]
    have hstep (k : ℕ) : G.playReward op min origin k ω+F (k+1) (G.playSite op min origin (k+1) ω)-F k (G.playSite op min origin k ω)≤
      h+shortBoundaryError M ε T k+G.playNoise op min origin F k ω := by
      have h := G.playPotentialStep_eq op min origin F k ω
      unfold playNoise
      linarith only [hpoint k,h]
    have htel := G.playTotal_potential op min origin F n ω
    have hup := Finset.sum_le_sum (fun k (_ : k∈Finset.range n) => hstep k)
    rw [htel,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hup
    apply (div_le_iff₀ hn').mpr
    have h1 : (1:ℝ)≤n := by exact_mod_cast hn1
    change |F n (G.playSite op min origin n ω)|≤ε*n at hEn
    change |∑ k∈Finset.range n, G.playNoise op min origin F k ω|≤ε*n at hnoise
    dsimp [C] at hC
    dsimp [ε] at hsum hEn hnoise hup
    linarith only [hup,hC,h1,hsum,(abs_le.mp hF0).2,(abs_le.mp hEn).1,(abs_le.mp hnoise).2,
      mul_le_mul_of_nonneg_left h1 hδ.le]

end Game
end
end FiniteRange.Games
