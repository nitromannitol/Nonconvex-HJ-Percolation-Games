import FiniteRange.Games.PathPadding
import FiniteRange.Games.NonnegativeEvaluation

/-! O2: deterministic passage from fixed nonzero displacement limits to
unrestricted one-player path convergence. Integer template padding gives
a finite collection of candidate limits for each tolerance. -/

open Filter Topology

namespace FiniteRange.Games

noncomputable section

variable {X A : Type*} [AddCommGroup X] [DecidableEq X]
variable [Fintype A] [Nonempty A] [DecidableEq A]

def templates (K : ℕ) : Finset (Multiset A) :=
  ((Finset.range (K+1)).biUnion (actionWords (A := A))).image (fun w : List A => (w:Multiset A))

omit [Nonempty A] in
theorem mem_templates (K : ℕ) (s : Multiset A) : s ∈ templates K ↔ s.card≤K := by
  classical
  constructor
  · intro hs
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨n,hn,hw⟩ := Finset.mem_biUnion.mp hw
    rw [Multiset.coe_card,mem_actionWords.mp hw]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  · intro hs
    refine Finset.mem_image.mpr ⟨s.toList,Finset.mem_biUnion.mpr ⟨s.card,?_,?_⟩,
      Multiset.coe_toList s⟩
    · exact Finset.mem_range.mpr (by omega)
    · exact mem_actionWords.mpr (Multiset.length_toList s)

def segmentAverage (q : A → X) (g : X → A → ℝ) (x : X) (s : Multiset A) (j : ℕ) : ℝ :=
  endpointTotal q g (j*s.card) x (x+j • templateDisplacement q s) / (j*s.card:ℕ)

omit [Nonempty A] [DecidableEq A] in
theorem segmentTotal_attained (q : A → X) (g : X → A → ℝ) (hg : ∀ x i, 0≤g x i)
    (x : X) (s : Multiset A) (j : ℕ) :
    ∃ w : List A, w.length=j*s.card ∧ x+pathDisplacement q w=x+j • templateDisplacement q s ∧
      pathReward q g x w=endpointTotal q g (j*s.card) x (x+j • templateDisplacement q s) := by
  apply endpointTotal_attained q g hg
  let w := (j • s).toList
  have he : (w:Multiset A)=j • s := Multiset.coe_toList _
  refine ⟨w,?_,?_⟩
  · rw [← Multiset.coe_card,he,template_card_nsmul]
  · change x+templateDisplacement q (w:Multiset A) = _
    rw [he,templateDisplacement_nsmul]

omit [Nonempty A] [DecidableEq A] in
theorem segmentAverage_range (q : A → X) (g : X → A → ℝ) {B : ℝ} (hB : 0≤B)
    (hg : ∀ x i, 0≤g x i ∧ g x i≤B) (x : X) (s : Multiset A) (j : ℕ) :
    0≤segmentAverage q g x s j ∧ segmentAverage q g x s j≤B := by
  obtain ⟨w,hw,_,he⟩ := segmentTotal_attained q g (fun x i => (hg x i).1) x s j
  have h := pathReward_bound q g hg x w
  unfold segmentAverage
  rw [← he,← hw]
  by_cases hz : w.length=0
  · simp [hz,hB]
  · have hn : 0<(w.length:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hz)
    exact ⟨div_nonneg h.1 hn.le,(div_le_iff₀ hn).mpr h.2⟩

omit [DecidableEq A] in
theorem segmentTotal_le_total (q : A → X) (g : X → A → ℝ)
    (hg : ∀ x i, 0≤g x i) (rule : Rule) (x : X) (s : Multiset A)
    (j n : ℕ) (hn : j*s.card≤n) :
    endpointTotal q g (j*s.card) x (x+j • templateDisplacement q s) ≤
      (singlePlayerGame q g).total rule n x := by
  obtain ⟨w,hw,_,he⟩ := segmentTotal_attained q g hg x s j
  rw [← he]
  have h := singlePlayer_total_ge_path q g rule x w
  rw [hw] at h
  exact h.trans ((singlePlayerGame q g).evaluation_mono_age rule zero_le_one zero_le_one
    (fun x i _ => hg x i) x hn)

theorem nat_div_tendsto (h : ℕ) (hh : 0<h) : Tendsto (fun n => n/h) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (k*h)] with n hn
  exact (Nat.le_div_iff_mul_le hh).mpr hn

/-- Fixed nonzero endpoint limits imply the unrestricted limit. The
supremum is over actual feasible displacement templates and repeated
segment lengths; no ergodicity is needed for this deterministic step. -/
theorem onePlayer_limit_from_segments (q : A → X) (g : X → A → ℝ) {B : ℝ} (hB : 0≤B)
    (hg : ∀ x i, 0≤g x i ∧ g x i≤B) (hmove : ∃ i, q i≠0)
    (rule : Rule) (x : X) (v : Multiset A → ℝ)
    (hv : ∀ s, templateDisplacement q s≠0 →
      Tendsto (segmentAverage q g x s) atTop (𝓝 (v s))) :
    Tendsto (fun n => (singlePlayerGame q g).average rule n x) atTop
      (𝓝 (sSup (v '' {s | templateDisplacement q s≠0}))) := by
  let E : Set ℝ := v '' {s | templateDisplacement q s≠0}
  let V := sSup E
  have hvr (s : Multiset A) (hs : templateDisplacement q s≠0) : 0≤v s∧v s≤B := by
    exact ⟨ge_of_tendsto (hv s hs) (Eventually.of_forall fun j => (segmentAverage_range q g hB hg x s j).1),
      le_of_tendsto (hv s hs) (Eventually.of_forall fun j => (segmentAverage_range q g hB hg x s j).2)⟩
  obtain ⟨i,hi⟩ := hmove
  have hE : E.Nonempty := ⟨v {i},{i},by simpa [templateDisplacement] using hi,rfl⟩
  have hEb : BddAbove E := by
    refine ⟨B,?_⟩
    rintro a ⟨s,hs,rfl⟩
    exact (hvr s hs).2
  have hV₀ : 0≤V := by
    obtain ⟨a,ha⟩ := hE
    obtain ⟨s,hs,rfl⟩ := ha
    exact (hvr s hs).1.trans (le_csSup hEb ⟨s,hs,rfl⟩)
  have hVB : V≤B := csSup_le hE (by rintro a ⟨s,hs,rfl⟩; exact (hvr s hs).2)
  have hcard (s : Multiset A) (hs : templateDisplacement q s≠0) : 0<s.card := by
    by_contra! h
    have hz : s=0 := Multiset.card_eq_zero.mp (by omega)
    exact hs (by simp [hz,templateDisplacement])
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlower : ∀ᶠ n : ℕ in atTop, V-ε < (singlePlayerGame q g).average rule n x := by
    obtain ⟨a,ha,hav⟩ := exists_lt_of_lt_csSup hE (show V-ε/2<V by linarith)
    obtain ⟨s,hs,rfl⟩ := ha
    let m := s.card
    have hm : 0<m := hcard s hs
    have ht := (hv s hs).comp (nat_div_tendsto m hm)
    have ht' := (tendsto_order.mp ht).1 (v s-ε/4) (by linarith)
    obtain ⟨n₀,hn₀⟩ := exists_nat_gt (4*B*m/ε)
    filter_upwards [ht',eventually_ge_atTop (n₀+1),eventually_ge_atTop m] with n hn hn' hnm
    let j := n/m
    have hj : 0<j := Nat.div_pos hnm hm
    have hp : 0<j*m := Nat.mul_pos hj hm
    have hnpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hnp : j*m≤n := Nat.div_mul_le_self _ _
    have hdiff : n-j*m < m := by
      have hm' := Nat.mod_lt n hm
      have h := Nat.mod_add_div n m
      dsimp [j] at *
      rw [mul_comm m (n/m)] at h
      omega
    have hbound := segmentAverage_range q g hB hg x s j
    have htotal := segmentTotal_le_total q g (fun x i => (hg x i).1) rule x s j n hnp
    have herror : B*((n:ℝ)-(j*m:ℕ))/n < ε/4 := by
      apply (div_lt_iff₀ hnpos).mpr
      have hm' : (n:ℝ)-(j*m:ℕ) ≤ m := by
        have h : (n:ℝ) ≤ ((j*m:ℕ):ℝ)+m := by exact_mod_cast (show n≤j*m+m by omega)
        linarith
      have hh := mul_le_mul_of_nonneg_left hm' hB
      have hnn : (4*B*m/ε) < (n:ℝ) := hn₀.trans_le (by exact_mod_cast (show n₀≤n by omega))
      have hmult := (div_lt_iff₀ hε).mp hnn
      nlinarith
    have hcomp : segmentAverage q g x s j - B*((n:ℝ)-(j*m:ℕ))/n ≤
        (singlePlayerGame q g).average rule n x := by
      unfold Game.average
      apply (le_div_iff₀ hnpos).mpr
      have hmass : segmentAverage q g x s j*(j*m:ℕ) =
          endpointTotal q g (j*m) x (x+j • templateDisplacement q s) := by
        dsimp [segmentAverage,m]
        exact div_mul_cancel₀ _ (by positivity)
      rw [sub_mul,div_mul_cancel₀ _ hnpos.ne']
      have hmul := mul_le_mul_of_nonneg_right hbound.2
        (sub_nonneg.mpr (by exact_mod_cast hnp : ((j*m:ℕ):ℝ)≤n))
      dsimp [m] at *
      nlinarith
    change v s-ε/4 < segmentAverage q g x s j at hn
    nlinarith
  have hupper : ∀ᶠ n : ℕ in atTop, (singlePlayerGame q g).average rule n x < V+ε := by
    obtain ⟨h,hh⟩ := exists_nat_gt (4*B*(Fintype.card A+1)/ε+1)
    have hh₀ : 0<h := by
      have hnon : 0 ≤ 4*B*(Fintype.card A+1)/ε := by positivity
      have hh' : (0:ℝ)<h := by linarith
      exact_mod_cast hh'
    let K := h+Fintype.card A+1
    let S := (templates K).filter (fun s => templateDisplacement q s≠0)
    classical
    have hS (s : Multiset A) (hs : s ∈ S) :
        ∀ᶠ n : ℕ in atTop, segmentAverage q g x s (n/h+1) < v s+ε/2 := by
      have hnon := (Finset.mem_filter.mp hs).2
      have hφ : Tendsto (fun n : ℕ => n/h+1) atTop atTop :=
        tendsto_atTop_mono (fun n => Nat.le_add_right (n/h) 1) (nat_div_tendsto h hh₀)
      exact (tendsto_order.mp ((hv s hnon).comp hφ)).2 _ (by linarith)
    have hSunif := (eventually_all_finset S).mpr hS
    obtain ⟨n₀,hn₀bound⟩ := exists_nat_gt (4*B*K/ε)
    filter_upwards [hSunif,eventually_gt_atTop 0,eventually_ge_atTop n₀] with n hn hn₀ hn'
    obtain ⟨w,hw,hpay⟩ := singlePlayer_total_attained q g rule n x
    obtain ⟨s,hs,hsK,hsnon,hcounts⟩ := rounded_nonzero_template q ⟨i,hi⟩ w h hh₀ (by rw [hw]; exact hn₀)
    let j := n/h+1
    let m := s.card
    rw [hw] at hcounts
    have hpad := pad_path_endpoint q g (fun x i => (hg x i).1) x w s j hcounts
    rw [hpay] at hpad
    have hm : 0<m := hs
    have hj : 0<j := Nat.succ_pos _
    have hlen : n≤j*m := by
      have h := Multiset.card_le_card hcounts
      rw [Multiset.coe_card,hw,template_card_nsmul] at h
      exact h
    have hmem : s ∈ S := Finset.mem_filter.mpr ⟨(mem_templates K s).mpr hsK,hsnon⟩
    have hseg := hn s hmem
    have hV : v s≤V := le_csSup hEb ⟨s,hsnon,rfl⟩
    have hbound := segmentAverage_range q g hB hg x s j
    have hmass : segmentAverage q g x s j*(j*m:ℕ) = endpointTotal q g (j*m) x (x+j • templateDisplacement q s) := by
      dsimp [segmentAverage,m]
      exact div_mul_cancel₀ _ (by positivity)
    have hnn : (0:ℝ)<n := by exact_mod_cast hn₀
    have hcost : B*((j*m:ℕ)-(n:ℝ))/n < ε/2 := by
      have hmul : j*h ≤ n+h := by
        dsimp [j]
        nlinarith [Nat.div_mul_le_self n h]
      have hdiv : (j:ℝ) ≤ (n:ℝ)/h+1 := by
        rw [show (n:ℝ)/h+1 = ((n:ℝ)+h)/h by rw [add_div,div_self (by positivity : (h:ℝ)≠0)]]
        exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hmul)
      have hmK : (m:ℝ)≤K := by exact_mod_cast hsK
      have hlim : (j*m:ℕ)≤((n:ℝ)/h+1)*K := by
        push_cast
        exact mul_le_mul hdiv hmK (by positivity) (by positivity)
      have hεh : B*(Fintype.card A+1)/(h:ℝ) < ε/4 := by
        apply (div_lt_iff₀ (by positivity : (0:ℝ)<h)).mpr
        have hh' : 4*B*(Fintype.card A+1)/ε < (h:ℝ) := by linarith
        have hh'' := (div_lt_iff₀ hε).mp hh'
        nlinarith
      have hεn : B*K/(n:ℝ) < ε/4 := by
        have he : 4*B*K/ε < (n:ℝ) := hn₀bound.trans_le (show (n₀:ℝ)≤n by exact_mod_cast hn')
        have h' := (div_lt_iff₀ hε).mp he
        apply (div_lt_iff₀ hnn).mpr
        nlinarith
      apply (div_lt_iff₀ hnn).mpr
      have hh' := (div_lt_iff₀ (by positivity : (0:ℝ)<h)).mp hεh
      have hn'' := (div_lt_iff₀ hnn).mp hεn
      have he : ((n:ℝ)/h+1)*K-n = (n:ℝ)*((Fintype.card A+1:ℕ):ℝ)/h+K := by
        dsimp [K]
        push_cast
        field_simp
        ring
      have hl := mul_le_mul_of_nonneg_left (sub_le_sub_right hlim (n:ℝ)) hB
      rw [he] at hl
      have hscale := mul_lt_mul_of_pos_left hεh hnn
      calc
        _ ≤ B*((n:ℝ)*((Fintype.card A+1:ℕ):ℝ)/h+K) := hl
        _ = (n:ℝ)*(B*(Fintype.card A+1)/h)+B*K := by push_cast; ring
        _ < (n:ℝ)*(ε/4)+ε/4*n := add_lt_add hscale hn''
        _ = _ := by ring
    have hcomp : (singlePlayerGame q g).average rule n x ≤ segmentAverage q g x s j+
        B*((j*m:ℕ)-(n:ℝ))/n := by
      unfold Game.average
      apply (div_le_iff₀ hnn).mpr
      rw [add_mul,div_mul_cancel₀ _ hnn.ne']
      have hmul := mul_le_mul_of_nonneg_right hbound.2
        (sub_nonneg.mpr (by exact_mod_cast hlen : (n:ℝ)≤(j*m:ℕ)))
      nlinarith
    linarith
  filter_upwards [hlower,hupper] with n hn hn'
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith,by linarith⟩

end
end FiniteRange.Games
