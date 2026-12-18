import FiniteRange.Games.TreeSlope
import FiniteRange.Games.TreeSpatialLocality

/-! O4: on a fixed compact residual-slope set, finitely many tilted
horizons detect every atypical start. The resulting mark is measurable
in its actual dependence ball and has exponentially small probability. -/

open MeasureTheory Filter Topology Set

namespace FiniteRange.Games

noncomputable section

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype A] [Nonempty A] {d : ℕ}

theorem retained_mark_event (tree : TurnTree A) (q : A→Site d) (g : Ω→PayoffField (Site d) A Unit)
    {D : ℝ} (hD : 0≤D) (hm : ∀ l, ‖embed (q l)‖≤D)
    (v : Space d→ℝ) (hv : ∀ p r, |v p-v r|≤D*dist p r)
    (htail : ∀ p ε, 0<ε → ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Site d,
      μ.real {ω | ε< |tree.tiltedTotal q p (g ω) n x/n-v p|}≤2*Real.exp (-c*n))
    (K : Set (Space d)) (hK : IsCompact K) (hne : K.Nonempty) {ε : ℝ} (hε : 0<ε) :
    ∃ mark : ℕ→Site d→Set Ω, ∃ C c : ℝ, 0<C∧0<c ∧
      (∀ (n : ℕ) x, MeasurableSet[restrictionSigma g {y | dist (embed y) (embed x)≤D*n}] (mark n x)) ∧
      (∀ᶠ n : ℕ in atTop, ∀ x, μ.real (mark n x)≤C*Real.exp (-c*n)) ∧
      ∀ n : ℕ, 0<n → ∀ x ω, ω∉mark n x → ∀ p∈K,
        |tree.tiltedTotal q p (g ω) n x/n-v p|≤ε := by
  classical
  let δ := ε/(4*(D+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hcover : K ⊆ ⋃ p : ↥K, Metric.ball (p:Space d) δ := by
    intro p hp
    exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩,Metric.mem_ball_self hδ⟩
  obtain ⟨N,hN⟩ := hK.elim_finite_subcover (fun p : ↥K => Metric.ball (p:Space d) δ)
    (fun _ => Metric.isOpen_ball) hcover
  have hNne : N.Nonempty := by
    obtain ⟨p,hp⟩ := hne
    obtain ⟨r,hr⟩ := Set.mem_iUnion.mp (hN hp)
    obtain ⟨hmem,_⟩ := Set.mem_iUnion.mp hr
    exact ⟨r,hmem⟩
  let T := ↥N
  letI : Nonempty T := ⟨⟨hNne.choose,hNne.choose_spec⟩⟩
  let mark := fun (n : ℕ) x => ⋃ p : T, {ω | ε/2< |tree.tiltedTotal q p.val.val (g ω) n x/n-v p.val.val|}
  choose c hc hgood using fun p : T => htail p.val.val (ε/2) (by positivity)
  let c₀ := finiteMin c
  let C := 2*(Fintype.card T:ℝ)
  have hc₀ : 0<c₀ := hc (argmin c)
  have hC : 0<C := by dsimp [C]; exact mul_pos (by norm_num) (by exact_mod_cast Fintype.card_pos)
  refine ⟨mark,C,c₀,hC,hc₀,?_,?_,?_⟩
  · intro n x
    apply MeasurableSet.iUnion
    intro p
    have hmeas := tree.tiltedTotal_restriction_measurable q p.val.val g hD hm n x
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hmeas.div_const _).sub_const _))
  · have h : ∀ᶠ n in atTop, ∀ p : T, ∀ x,
        μ.real {ω | ε/2< |tree.tiltedTotal q p.val.val (g ω) n x/n-v p.val.val|}≤2*Real.exp (-c p*n) := by
      rw [Filter.eventually_all]
      exact hgood
    filter_upwards [h] with n hn x
    calc
      _≤∑ p : T, μ.real {ω | ε/2< |tree.tiltedTotal q p.val.val (g ω) n x/n-v p.val.val|} := measureReal_iUnion_fintype_le _
      _≤∑ _p : T, 2*Real.exp (-c₀*n) := Finset.sum_le_sum fun p _ => (hn p x).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right (finiteMin_le c p) (Nat.cast_nonneg (α:=ℝ) n)])) (by norm_num))
      _=_ := by simp [C]; ring
  · intro n hn x ω hω p hp
    obtain ⟨r,hr⟩ := Set.mem_iUnion.mp (hN hp)
    obtain ⟨hmem,hnear⟩ := Set.mem_iUnion.mp hr
    let a : T := ⟨r,hmem⟩
    have hgood : |tree.tiltedTotal q r.val (g ω) n x/n-v r.val|≤ε/2 := by
      by_contra! h
      exact hω (Set.mem_iUnion.mpr ⟨a,h⟩)
    have h₁ := tree.tiltedTotal_average_lip q (g ω) hm hD p r.val hn x
    have h₂ := hv r.val p
    rw [dist_comm r.val p] at h₂
    have hd : D*dist p r.val≤ε/4 := by
      have h := mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hnear).le hD
      dsimp [δ] at h
      have he : D*(ε/(4*(D+1)))≤ε/4 := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith
      exact h.trans he
    rw [show tree.tiltedTotal q p (g ω) n x/n-v p=
      (tree.tiltedTotal q p (g ω) n x/n-tree.tiltedTotal q r.val (g ω) n x/n)+
      ((tree.tiltedTotal q r.val (g ω) n x/n-v r.val)+(v r.val-v p)) by ring]
    exact (abs_add_le _ _).trans (by linarith [(abs_add_le (tree.tiltedTotal q r.val (g ω) n x/n-v r.val) (v r.val-v p)),h₁,h₂,hgood,hd])

end
end FiniteRange.Games
