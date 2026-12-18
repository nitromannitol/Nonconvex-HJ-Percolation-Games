import FiniteRange.Games.RetainedUpperBlocks
import FiniteRange.Games.PowerTail

/-! O4: retain a fixed positive-progress tree, allowing a compact
set of residual slopes. Once the pure decision gaps are sufficiently
large, the actual full game is exponentially unlikely to exceed
the deterministic retained limit at any fixed start. -/

open MeasureTheory Filter Topology
open scoped Classical

namespace FiniteRange.Games
noncomputable section

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype A] [Nonempty A] {d : ℕ}

namespace TurnTree

theorem total_remainder_upper {X : Type*} [AddCommGroup X] (tree : TurnTree A)
    (q : A→X) (g : X→A→ℝ) {M : ℝ} (hb : ∀ x a, |g x a|≤M) (n k : ℕ) (x : X) :
    tree.total q g (n+k) x≤tree.total q g n x+M*k := by
  rw [tree.total_split,← tree.pathTree_total,← value_add_const]
  exact (tree.pathTree n).value_mono (fun w => add_le_add_right (abs_le.mp (tree.total_bound q g hb k _)).2 _)

end TurnTree

theorem retained_upper_tail (tree T : TurnTree A) (q : A→Site d) (u : Space d) {a : ℝ}
    (ha : 0<a) (hgain : ∀ p : TurnTree.MaxTurnPlan T, ∀ r : TurnTree.MinTurnPlan T,
      a≤T.planValue (fun l => linearPotential u (q l)) p r)
    (g : Ω→PayoffField (Site d) A Unit) {M : ℝ} (hs : StandingHypotheses μ g M)
    (D : ℕ) (hm : ∀ l, ‖embed (q l)‖≤D) (R : ℝ) (hR : 0≤R)
    (v : Space d→ℝ) (hv : ∀ p r, |v p-v r|≤(D:ℝ)*dist p r)
    (htail : ∀ p ε, 0<ε → ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Site d,
      μ.real {ω | ε< |T.tiltedTotal q p (g ω) n x/n-v p|}≤2*Real.exp (-c*n))
    {ε : ℝ} (hε : 0<ε) :
    ∃ κ>0, ∀ f : A→ℝ, tree.value f=0 → tree.orderedRetained f=T →
      tree.separatedGaps f κ → ∀ p : Space d, ‖p‖≤R →
      ∃ c>0, ∀ᶠ n : ℕ in atTop, ∀ x : Site d,
        μ.real {ω | v p+ε<tree.total q (fun y l => g ω y l ()-linearPotential p (q l)+f l) n x/n}≤2*Real.exp (-c*n) := by
  let M' := M+|v 0|+(D:ℝ)*R+1
  have hM' : 0<M' := by dsimp [M']; have := hs.bound_nonneg; positivity
  have hv' (p : Space d) (hp : ‖p‖≤R) : |v p|≤M' := by
    have h := hv p 0
    rw [dist_zero_right] at h
    have hb := abs_add_le (v p-v 0) (v 0)
    rw [sub_add_cancel] at hb
    dsimp [M']
    linarith only [h,hb,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) D),hs.bound_nonneg]
  have hpay : ∀ᵐ ω ∂μ, ∀ p : Space d, ‖p‖≤R → ∀ y l,
      |g ω y l ()-linearPotential p (q l)|≤M' := by
    filter_upwards [hs.bounded] with ω hω p hp y l
    have h := (linearPotential_bound p (q l)).trans (mul_le_mul hp (hm l) (norm_nonneg _) hR)
    dsimp [M']
    exact (abs_sub _ _).trans (by linarith only [hω y l (),h,abs_nonneg (v 0)])
  let height := fun l => linearPotential u (q l)
  obtain ⟨b,c,hb,hc,hshort⟩ := T.pathTree_shortfall height ha
    (show 0<‖u‖*(D:ℝ)+1 by positivity)
    (fun l => (linearPotential_bound u (q l)).trans (by
      have hh := mul_le_mul_of_nonneg_left (hm l) (norm_nonneg u)
      linarith only [hh])) hgain
  obtain ⟨mark,C₁,c₁,hC₁,hc₁,hlocal,hmark,hgood⟩ := retained_mark_event T q g (Nat.cast_nonneg D) hm v hv htail
    (Metric.closedBall 0 R) (isCompact_closedBall _ _) ⟨0,Metric.mem_closedBall_self hR⟩ (show 0<ε/8 by positivity)
  obtain ⟨ρ,hρ,hdep⟩ := hs.finiteRange
  let r := ρ+1
  have hr : 0<r := by dsimp [r]; linarith
  have hrρ : ρ<r := by dsimp [r]; linarith
  let C := 1+2*‖u‖*(D:ℝ)/b
  have hC : 0≤C := by dsimp [C]; positivity
  let θ := ε/(16*(M'+1))
  have hθ : 0<θ := by dsimp [θ]; positivity
  have hθ' : 2*M'*θ≤ε/8 := by
    dsimp [θ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hε]
  obtain ⟨K,hK⟩ := exists_nat_gt (‖u‖*(4*D+r)/(b/2))
  have hK' : ‖u‖*(4*D+r)≤(K:ℝ)*(b/2) := ((div_lt_iff₀ (half_pos hb)).mp hK).le
  let c₂ := c₁/2
  have hc₂ : 0<c₂ := half_pos hc₁
  have hexp : ∀ᶠ l : ℕ in atTop, C₁*Real.exp (-c₂*l)≤1 := by
    have h := exponential_tail_power (fun n (_ : Unit) => C₁*Real.exp (-c₂*n)) hc₂ hC₁ (Eventually.of_forall fun n _ => le_rfl) 0
    filter_upwards [h] with n hn
    simpa using hn ()
  have hmark' : ∀ᶠ l : ℕ in atTop, ∀ x, μ.real (mark l x)≤Real.exp (-c₂*l) := by
    filter_upwards [hexp,hmark] with l he hm' x
    apply (hm' x).trans
    have hh := mul_le_mul_of_nonneg_right he (Real.exp_pos (-c₂*l)).le
    rw [mul_assoc,← Real.exp_add,one_mul] at hh
    convert hh using 2 <;> dsimp [c₂] <;> ring
  have hshortSmall : ∀ᶠ l : ℕ in atTop, 2*M'*C*Real.exp (-c*l)≤ε/8 := by
    have hlim : Tendsto (fun l : ℕ => Real.exp (-c*l)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (by
        simpa only [Function.comp_def,neg_mul] using
          (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)))
    have ht := hlim.const_mul (2*M'*C)
    rw [mul_zero] at ht
    exact ht.eventually (eventually_le_nhds (show 0<ε/8 by positivity))
  let α := c₂*θ/(2*K+3:ℕ)
  have hα : 0<α := by dsimp [α]; positivity
  have hpoly : ∀ᶠ l : ℕ in atTop, ((2*D*l+1:ℝ)^d*2)*Real.exp (-α*l)≤1/2 := by
    have hlim : Tendsto (fun l : ℕ => (l:ℝ)^d*Real.exp (-α*l)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Real.rpow_natCast] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d:ℝ) α hα).comp tendsto_natCast_atTop_atTop
    have ht := hlim.const_mul ((2*(D:ℝ)+1)^d*2)
    rw [mul_zero] at ht
    filter_upwards [ht.eventually (eventually_le_nhds (show 0<(1:ℝ)/2 by norm_num)),eventually_ge_atTop 1] with l hl hl'
    have hle : 2*(D:ℝ)*l+1≤(2*(D:ℝ)+1)*l := by
      have hre : (1:ℝ)≤l := by exact_mod_cast hl'
      linarith only [hre]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle _) (by norm_num)) (Real.exp_pos _).le).trans
    rw [mul_pow]
    calc
      _=((2*(D:ℝ)+1)^d*2)*((l:ℝ)^d*Real.exp (-α*l)) := by ring
      _≤_ := hl
  obtain ⟨l,⟨hl,hlmark⟩,hlsmall,hlpoly⟩ := (((eventually_ge_atTop 1).and hmark').and (hshortSmall.and hpoly)).exists
  let κ := 2*(M'*l)*(C+1)+1
  have hκ : 0<κ := by dsimp [κ]; positivity
  refine ⟨κ,hκ,fun f hf hret hgap p hp => ?_⟩
  let η := Real.exp (-c*l)
  let δ := ε*l/8
  let F := fun ω y a => g ω y a ()-linearPotential p (q a)
  have hcharge : 2*(M'*l)*C≤κ-2*(M'*l) := by dsimp [κ]; ring_nf; linarith
  have hret' (ω : Ω) (hω : ∀ y l, |F ω y l|≤M') (y : Site d) :
      T.total q (F ω) l y≤v p*l+δ+2*(M'*l)*(if ω∈mark l y then (1:ℝ) else 0) := by
    by_cases hmark : ω∈mark l y
    · simp [slowCount,hmark]
      have h₁ := (abs_le.mp (T.total_bound q _ hω l y)).2
      have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp (hv' p hp)).1 (Nat.cast_nonneg (α:=ℝ) l)
      have hδ : 0≤δ := by dsimp [δ]; positivity
      linarith only [h₁,h₂,hδ]
    · simp [slowCount,hmark]
      have hh := hgood l (by omega) y ω hmark p (by simpa [Metric.mem_closedBall,dist_zero_right] using hp)
      have hl' : 0<(l:ℝ) := by exact_mod_cast (show 0<l by omega)
      have hh' := (div_le_iff₀ hl').mp (by linarith only [(abs_le.mp hh).2] :
        T.tiltedTotal q p (g ω) l y/l≤v p+ε/8)
      change T.total q (F ω) l y≤(v p+ε/8)*l at hh'
      dsimp [δ]
      linarith only [hh']
  let Mf := M'+∑ a : A,|f a|
  have hMf : 0≤Mf := add_nonneg hM'.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hF (ω : Ω) (hω : ∀ y l, |F ω y l|≤M') : ∀ y a, |F ω y a+f a|≤Mf :=
    fun y a => (abs_add_le _ _).trans (add_le_add (hω y a) (Finset.single_le_sum (fun a _ => abs_nonneg (f a)) (Finset.mem_univ a)))
  let rate := Real.log 2/(l:ℝ)
  have hrate : 0<rate := div_pos (Real.log_pos (by norm_num)) (by exact_mod_cast (show 0<l by omega))
  refine ⟨rate,hrate,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (Nat.ceil (4*(Mf+M')*l/ε))] with n hn hn' x
  let B := n/l
  obtain ⟨E,hE,hrecord⟩ := marked_record_event g hr hrρ hdep D l B hl x (mark l) (hlocal l) u hb hc₂ hθ K hK' hlmark
  have hE' : μ.real E≤(1/2:ℝ)^B := by
    apply hE.trans
    have he : -c₂*l*θ*B/(2*K+3:ℕ)=(B:ℝ)*(-α*l) := by dsimp [α]; ring
    rw [he,Real.exp_nat_mul,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hlpoly _
  have hprob : μ.real E≤2*Real.exp (-rate*n) := by
    apply hE'.trans
    have hbl : (B:ℝ)*(l:ℝ)≤n := by exact_mod_cast Nat.div_mul_le_self n l
    have hbl' : (n:ℝ)<(B:ℝ)*l+l := by
      have hh := (Nat.div_lt_iff_lt_mul (show 0<l by omega)).mp (Nat.lt_succ_self (n/l))
      have hh' : n<B*l+l := by simpa [B,Nat.succ_mul] using hh
      exact_mod_cast hh'
    have hh : (1/2:ℝ)^B=Real.exp (-(B:ℝ)*Real.log 2) := by
      rw [show -(B:ℝ)*Real.log 2=(B:ℝ)*(-Real.log 2) by ring,Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
      norm_num
    rw [hh]
    calc
      _≤Real.exp (Real.log 2+ -rate*n) := by
        apply Real.exp_le_exp.mpr
        have hl' : 0<(l:ℝ) := by exact_mod_cast (show 0<l by omega)
        dsimp [rate]
        have hh := mul_le_mul_of_nonneg_right hbl'.le (Real.log_pos (by norm_num : (1:ℝ)<2)).le
        have he : ((Real.log 2)/(l:ℝ))*l=Real.log 2 := div_mul_cancel₀ _ hl'.ne'
        apply le_of_mul_le_mul_right _ hl'
        nlinarith only [hh,he,show ((Real.log 2/l)*n)*l=Real.log 2*n by rw [mul_right_comm,he]]
      _=_ := by rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
  apply (ENNReal.toReal_mono (measure_ne_top μ E) (measure_mono_ae ?_)).trans hprob
  filter_upwards [hpay] with ω hω hbad
  change v p+ε<tree.total q (fun y l => g ω y l ()-linearPotential p (q l)+f l) n x/n at hbad
  by_contra hnot
  have hw := hω p hp
  have hcount (w : List (List A×Bool)) (hwlen : w.length=B) (hllen : ∀ a∈w,a.1.length=l) :
      (∑ i∈Finset.range B,slowCount (fun i => ω∈mark l (TurnTree.blockStarts q x w i)) i)≤
        θ*B+C*∑ i∈Finset.range B,slowCount (fun i =>
          (TurnTree.blockAt w i).2=true ∨ ((TurnTree.blockAt w i).1.map height).sum<b*l) i := by
    apply hrecord ω hnot (TurnTree.blockStarts q x w) rfl
    · intro i
      change dist (embed (TurnTree.pathEnd q (TurnTree.blockStarts q x w i) (TurnTree.blockAt w i).1)) _≤_
      exact (TurnTree.pathEnd_dist q (Nat.cast_nonneg D) hm _ _).trans (mul_le_mul_of_nonneg_left
        (by exact_mod_cast TurnTree.blockAt_length w hllen i) (Nat.cast_nonneg D))
    · intro i hi
      rw [TurnTree.blockStarts,TurnTree.pathEnd_height]
      exact le_of_not_gt (fun ht => hi (Or.inr ht))
  have hupper := tree.retained_upper_blocks q (F ω) f height T l B x (fun y=>ω∈mark l y) hM'.le hC
    hκ hgap hf hret hw (hret' ω hw) (hshort l) hcharge hcount
  have he₁ : l*B≤n := by exact (by rw [mul_comm]; exact Nat.div_mul_le_self n l)
  have he₂ : n-l*B<l := by
    have hh := Nat.mod_lt n (show 0<l by omega)
    have hh' := Nat.div_add_mod n l
    dsimp [B] at *
    omega
  have hrem := tree.total_remainder_upper q (fun y a=>F ω y a+f a) (hF ω hw) (l*B) (n-l*B) x
  rw [Nat.add_sub_of_le he₁] at hrem
  have hbound : (v p*l+δ+2*(M'*l)*θ+2*(M'*l)*C*η)*B≤(v p+ε/2)*(l*B:ℕ) := by
    push_cast
    dsimp [δ,η]
    have h := mul_le_mul_of_nonneg_right hθ' (Nat.cast_nonneg (α:=ℝ) l)
    have hh := mul_le_mul_of_nonneg_right hlsmall (Nat.cast_nonneg (α:=ℝ) l)
    have hh' := mul_le_mul_of_nonneg_right (show v p*l+ε*l/8+2*(M'*l)*θ+2*(M'*l)*C*Real.exp (-c*l)≤(v p+ε/2)*l by nlinarith only [h,hh,hε, Nat.cast_nonneg (α:=ℝ) l]) (Nat.cast_nonneg (α:=ℝ) B)
    simpa only [mul_assoc] using hh'
  have hnreal : 0<(n:ℝ) := by exact_mod_cast hn
  have hbad' := (lt_div_iff₀ hnreal).mp hbad
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp (hv' p hp)).1 (Nat.cast_nonneg (α:=ℝ) (n-l*B))
  have h₂ := mul_le_mul_of_nonneg_left (show ((n-l*B:ℕ):ℝ)≤l by exact_mod_cast he₂.le) (add_nonneg hMf hM'.le)
  have h₃ : 4*(Mf+M')*l/ε≤n := (Nat.le_ceil _).trans (by exact_mod_cast hn')
  have h₄ := (div_le_iff₀ hε).mp h₃
  have h₅ : ((l*B:ℕ):ℝ)+((n-l*B:ℕ):ℝ)=n := by exact_mod_cast Nat.add_sub_of_le he₁
  have h₆ := congrArg (fun t : ℝ => v p*t) h₅
  have h₇ := congrArg (fun t : ℝ => ε*t) h₅
  dsimp [η] at hbound
  dsimp [F] at hupper hrem
  have hfull := hrem.trans (add_le_add (hupper.trans hbound) (le_refl (Mf*((n-l*B:ℕ):ℝ))))
  have hfull' : tree.total q (fun y l => g ω y l ()-linearPotential p (q l)+f l) n x≤v p*n+ε*n/2+(Mf+M')*l := by
    calc
      _≤(v p+ε/2)*((l*B:ℕ):ℝ)+Mf*((n-l*B:ℕ):ℝ) := hfull
      _≤_ := by nlinarith only [h₁,h₂,h₆,h₇,mul_nonneg hε.le (Nat.cast_nonneg (α:=ℝ) (n-l*B))]
  nlinarith only [hbad',hfull',h₄,mul_pos hε hnreal]

end
end FiniteRange.Games
