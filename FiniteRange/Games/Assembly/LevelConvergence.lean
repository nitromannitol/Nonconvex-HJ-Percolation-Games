import FiniteRange.Games.Assembly.LevelCompactTail
import FiniteRange.Games.Assembly.ProportionalAE

/-! H10. Actual tilted games on a fixed translate. Compact slope sets
have a common payoff and effective-value bound. Countably many closed
slope balls give a single event for every compact set of slopes. -/
open Filter Set Metric MeasureTheory FiniteRange.Shared
namespace FiniteRange.Games.TranslateModel
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem compact_game_bounds (pos : X→+E) (hdist : ∀ x y, dist x y=‖pos x-pos y‖)
    {r : TailKind} {M : ℝ} (_hM : 0≤M)
    (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j|≤M)
    {Q : Set E} (hQ : IsCompact Q) :
    ∃ B : ℝ, 0≤B ∧ (∀ p : Q, |m.level pos r p.val|≤B) ∧
      (∀ᵐ ω ∂μ, ∀ (p : Q) x i j, |(m.tiltedGame pos ω p.val).reward x i j|≤B) := by
  obtain ⟨P,hP⟩ := hQ.isBounded.exists_norm_le
  obtain ⟨C,hC⟩ := (hQ.image (m.level_continuous pos hdist hpay r)).isBounded.exists_norm_le
  let B := max (M+m.D*max 0 P) (max 0 C)
  have hB : 0≤B := (le_max_left 0 C).trans (le_max_right _ _)
  refine ⟨B,hB,fun p => ?_,?_⟩
  · have hh := hC _ (mem_image_of_mem _ p.property)
    exact (show |m.level pos r p.val|≤C from by simpa only [Real.norm_eq_abs] using hh).trans
      ((le_max_right 0 C).trans (le_max_right _ _))
  · filter_upwards [hpay] with ω hw p x i j
    exact (m.projected_payoff pos hdist p.val hw x i j).trans
      ((add_le_add_right (mul_le_mul_of_nonneg_left ((hP p.val p.property).trans (le_max_right _ _)) m.pos.le) M).trans
        (le_max_left _ _))

theorem coincident_compact_limits (pos : X→+E) (hdist : ∀ x y, dist x y=‖pos x-pos y‖)
    {r : TailKind} {M : ℝ} (hM : 0≤M)
    (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j|≤M)
    {Q : Set E} (hQ : IsCompact Q) (heq : ∀ p∈Q, m.floorLevel pos r p=m.level pos r p) :
    let G := fun ω (p : Q) => m.tiltedGame pos ω p.val
    let h := fun p : Q => m.level pos r p.val
    (∀ A≥0, ∀ ε>0, r.small atTop Nat.cast
      (fun n : ℕ => μ.real (horizonBad G m.rule 0 h A ε n))) ∧
    (∀ A≥0, ∀ ε>0, r.small atTop id
      (fun t : ℝ => μ.real (discountBad G m.rule 0 h A ε t))) ∧
    ∀ᵐ ω ∂μ, HorizonConverges (G ω) m.rule 0 h ∧ DiscountConverges (G ω) m.rule 0 h := by
  let G := fun ω (p : Q) => m.tiltedGame pos ω p.val
  let h := fun p : Q => m.level pos r p.val
  have htail : ∀ A≥0, ∀ ε>0, r.small atTop Nat.cast
      (fun n : ℕ => μ.real (horizonBad G m.rule 0 h A ε n)) :=
    fun _ hA _ he => m.coincident_compact_tail pos hdist hpay hQ heq hA he
  obtain ⟨B,hB,hh,hp⟩ := m.compact_game_bounds pos hdist hM hpay hQ (r:=r)
  have hm : ∀ᵐ ω ∂μ, ∀ p x i j, dist ((G ω p).next x i j) x≤m.D :=
    Eventually.of_forall fun ω p x i j => m.jump x i j
  exact ⟨htail,
    discount_tail_of_horizon G m.rule 0 h hB m.pos.le hh hp hm r htail,
    proportional_ae_of_tail G m.rule 0 h hB m.pos.le hh hp hm r htail⟩

variable [FiniteDimensional ℝ E]

theorem coincident_common_event (pos : X→+E) (hdist : ∀ x y, dist x y=‖pos x-pos y‖)
    {r : TailKind} {M : ℝ} (hM : 0≤M)
    (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j|≤M)
    (heq : ∀ p, m.floorLevel pos r p=m.level pos r p) :
    ∀ᵐ ω ∂μ, ∀ Q : Set E, IsCompact Q →
      HorizonConverges (fun p : Q => m.tiltedGame pos ω p.val) m.rule 0
        (fun p : Q => m.level pos r p.val) ∧
      DiscountConverges (fun p : Q => m.tiltedGame pos ω p.val) m.rule 0
        (fun p : Q => m.level pos r p.val) := by
  have hb (k : ℕ) : ∀ᵐ ω ∂μ,
      HorizonConverges (fun p : closedBall (0:E) (k:ℝ) => m.tiltedGame pos ω p.val)
        m.rule 0 (fun p => m.level pos r p.val) ∧
      DiscountConverges (fun p : closedBall (0:E) (k:ℝ) => m.tiltedGame pos ω p.val)
        m.rule 0 (fun p => m.level pos r p.val) :=
    (m.coincident_compact_limits pos hdist hM hpay (isCompact_closedBall _ _) (fun p _ => heq p)).2.2
  filter_upwards [ae_all_iff.mpr hb] with ω hw Q hQ
  obtain ⟨B,hB⟩ := hQ.isBounded.exists_norm_le
  obtain ⟨k,hk⟩ := exists_nat_gt B
  let lift : Q→closedBall (0:E) (k:ℝ) := fun p => ⟨p.val,by
    rw [mem_closedBall,dist_zero_right]
    exact (hB p.val p.property).trans hk.le⟩
  constructor
  · intro A hA ε hε
    filter_upwards [(hw k).1 A hA ε hε] with n hn p x hx
    exact hn (lift p) x hx
  · intro A hA ε hε
    filter_upwards [(hw k).2 A hA ε hε] with t ht p x hx
    exact ht (lift p) x hx

end
end FiniteRange.Games.TranslateModel
