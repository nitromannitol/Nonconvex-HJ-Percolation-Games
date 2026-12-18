import FiniteRange.Games.LineRunningMin

/-! L2/L5, deterministic total charge of the weighted low-root marks.
Clipping the running minimum at the crossing level counts exactly the
crossing drop and all later drops, with no charge for earlier losses. -/
open scoped BigOperators
namespace FiniteRange.Games
noncomputable section

def LowRoot (F : ℤ → ℝ) (ε level : ℝ) (k : ℤ) : Prop :=
  F k<level ∧ ∀ z≤k, -ε*((k-z:ℤ):ℝ)≤F z-F k

def rootWeight (F K : ℤ → ℝ) (ε level : ℝ) (m k : ℤ) : ℝ := by
  classical
  exact if LowRoot F ε level k then K (k-m)+ε*m else 0

/-- Each loss of the clipped running minimum is bounded by the mark
weight at that site, using the existing strict-drop and charge lemmas. -/
theorem clipped_min_drop (F K : ℤ → ℝ) {ε B level : ℝ} (hε : 0<ε)
    (hF : ∀ x, |F x|≤B) {m r k : ℤ} (hm : 0<m) (hkr : k≤r)
    (hK : ∀ x, 0≤K x) (hcost : ∀ x, F x-F (x+m)≤K x) :
    min level (runningMin F ε r (k-1))-min level (runningMin F ε r k) ≤
      rootWeight F K ε level m k := by
  have hweight : 0≤rootWeight F K ε level m k := by
    unfold rootWeight
    split_ifs
    · linarith [hK (k-m),mul_nonneg hε.le (show 0 ≤ (m:ℝ) by positivity)]
    · exact le_rfl
  by_cases h : min level (runningMin F ε r k)<min level (runningMin F ε r (k-1))
  · have hdrop : runningMin F ε r k<runningMin F ε r (k-1) := by
      by_contra! h'
      exact h.not_ge (min_le_min_left _ h')
    have hlev : runningMin F ε r k<level := by
      by_contra! h'
      rw [min_eq_left h'] at h
      exact h.not_ge (min_le_left _ _)
    have hmark := runningMin_low_mark F hε hF hkr hdrop hlev
    rw [rootWeight,if_pos (show LowRoot F ε level k from hmark),min_eq_right hlev.le]
    exact (sub_le_sub_right (min_le_right _ _) _).trans
      (runningMin_drop_charge F K hε hF hm hcost r k hdrop)
  · linarith

/-- A telescope across the entire marked interval. The initial height
must be above the crossing level and the endpoint is genuinely low. -/
theorem line_mark_weight (F K : ℤ → ℝ) {ε B level : ℝ} (hε : 0<ε)
    (hF : ∀ x, |F x|≤B) {m r k₀ : ℤ} (hm : 0<m) (hk₀ : k₀≤r)
    (hK : ∀ x, 0≤K x) (hcost : ∀ x, F x-F (x+m)≤K x)
    (hstart : level≤runningMin F ε r k₀) :
    level-F r ≤ ∑ i ∈ Finset.range (r-k₀).toNat,
      rootWeight F K ε level m (k₀+(i:ℤ)+1) := by
  let n := (r-k₀).toNat
  have hn : k₀+(n:ℤ)=r := by dsimp [n]; omega
  let A := fun k => min level (runningMin F ε r k)
  have htel : ∀ j≤n, A k₀-A (k₀+(j:ℤ)) ≤
      ∑ i ∈ Finset.range j, rootWeight F K ε level m (k₀+(i:ℤ)+1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hstep := clipped_min_drop F K (level := level) hε hF hm
        (r := r) (k := k₀+(j:ℤ)+1) (by omega) hK hcost
      change A (k₀+(j:ℤ)+1-1)-A (k₀+(j:ℤ)+1) ≤ _ at hstep
      rw [add_sub_cancel_right] at hstep
      rw [Finset.sum_range_succ,Nat.cast_succ,← add_assoc k₀]
      linarith [ih (by omega)]
  have hh := htel n le_rfl
  rw [hn] at hh
  have hfinal : A r ≤ F r := by
    refine (min_le_right _ _).trans ?_
    simpa using runningMin_le_candidate F hε hF r r r le_rfl
  have hinit : A k₀=level := min_eq_left hstart
  rw [hinit] at hh
  exact (sub_le_sub_left hfinal _).trans hh

/-- Moving the initial running minimum far enough left puts every
candidate above the crossing level using only the global height bound. -/
theorem runningMin_initial_above (F : ℤ → ℝ) {ε B level : ℝ} (hε : 0<ε)
    (hF : ∀ x, |F x|≤B) (r k₀ : ℤ) (hscale : level≤-B+ε*((r-k₀:ℤ):ℝ)) :
    level≤runningMin F ε r k₀ := by
  obtain ⟨x,hx,he,_⟩ := runningMin_attained F hε hF r k₀
  rw [he]
  have hh : ((r-k₀:ℤ):ℝ)≤((r-x:ℤ):ℝ) := by exact_mod_cast (show r-k₀≤r-x by omega)
  linarith [(abs_le.mp (hF x)).1,mul_le_mul_of_nonneg_left hh hε.le]

end
end FiniteRange.Games
