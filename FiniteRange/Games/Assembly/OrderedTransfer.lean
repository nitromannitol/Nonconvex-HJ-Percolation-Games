import FiniteRange.Games.Assembly.OrderedNet
import FiniteRange.Games.Assembly.OrderShift

/-! Apply the one-way spatial estimate to nets of successors for H2
and nets of predecessors for H3. -/
open MeasureTheory Filter Set Metric
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E ι : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]
  (pos : X →+ E) (b : Module.Basis ι ℝ E)

def OrderedClose (p : X →+ ℝ) (R : Rate (atTop : Filter ℕ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ᶠ z in R.good μ, ∀ x y, dist x 0 ≤ 2*z.1 → dist y 0 ≤ 2*z.1 →
      dist x y ≤ δ*z.1 → (∀ i, 0 ≤ b.coord i (pos y-pos x)) →
        m.mean p z.1 x z.2 ≤ m.mean p z.1 y z.2 + ε

variable (hdist : ∀ x y, dist x y = ‖pos x-pos y‖) (hcover : CoversSpace pos)
include hdist hcover

private theorem shift_comparison {R : Rate (atTop : Filter ℕ)}
    {p : X →+ ℝ} (h : m.OrderedClose pos b p R)
    {ε : ℝ} (he : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ ∃ t : ℕ → X, ∀ᶠ z in R.good μ,
      ∀ x y, dist x y ≤ 2*(w*z.1) →
        (dist (x+t z.1) 0 ≤ z.1 ∨ dist y 0 ≤ z.1) →
        m.mean p z.1 y z.2 ≤ m.mean p z.1 (x+t z.1) z.2 + ε := by
  classical
  obtain ⟨δ,hδ,hδ',hc⟩ := h ε he
  obtain ⟨w,hw,hw',hs⟩ := order_shift pos hdist hcover b hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  let t := fun n => if hn : N ≤ n then (hN n hn).choose else 0
  refine ⟨w,hw,hw',t,?_⟩
  filter_upwards [hc,R.of_eventually μ (P := fun n _ => N ≤ n)
    ((eventually_ge_atTop N).mono fun _ hn _ => hn)] with z hz hn
  intro x y hxy hd
  have ht : t z.1 = (hN z.1 hn).choose := dif_pos hn
  rw [ht] at hd ⊢
  obtain ⟨hdist',ho⟩ := (hN z.1 hn).choose_spec x y hxy
  rw [dist_comm] at hdist'
  have hle := hdist'.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hδ')
  apply hz _ _ _ _ hdist' ho
  · rcases hd with hx | hy
    · linarith only [hx,hle,dist_triangle y (x+(hN z.1 hn).choose) 0]
    · linarith only [hy,dist_nonneg (x:=y) (y:=0)]
  · rcases hd with hx | hy
    · linarith only [hx,dist_nonneg (x:=x+(hN z.1 hn).choose) (y:=0)]
    · rw [dist_comm] at hle
      linarith only [hy,hle,dist_triangle (x+(hN z.1 hn).choose) y 0]

theorem ordered_low_ball {p : X →+ ℝ}
    (h : m.OrderedClose pos b p (vanishing atTop)) : m.LowBall p := by
  intro a k hak hh
  obtain ⟨w,hw,hw',t,ht⟩ := m.shift_comparison pos b hdist hcover h (sub_pos.mpr hak)
  have hnet := m.hit_net p hw hw' (fun n => -t n) (hh w hw hw')
  filter_upwards [ht,hnet] with z hz hn
  intro x hx
  obtain ⟨y,hy,hk⟩ := hn (x-t z.1) (by
    simpa only [sub_eq_add_neg,zero_add,one_mul] using (m.shift x 0 (-t z.1)).le.trans hx)
  have hxy := hz (x-t z.1) y hy (Or.inl (by rwa [sub_add_cancel]))
  rw [sub_add_cancel] at hxy
  linarith only [hk,hxy]

theorem ordered_upper {p : X →+ ℝ} {R : Rate (atTop : Filter ℕ)}
    (h : m.OrderedClose pos b p R) {a k : ℝ} (hak : a < k)
    (ha : ∀ᶠ z in R.good μ, m.mean p z.1 0 z.2 ≤ a) :
    ∀ᶠ z in R.good μ, m.peak p 1 z ≤ k := by
  obtain ⟨w,hw,hw',t,ht⟩ := m.shift_comparison pos b hdist hcover h (sub_pos.mpr hak)
  have hnet := m.point_net p hw hw' t ha
  filter_upwards [ht,hnet] with z hz hn
  obtain ⟨x,hx,he,_⟩ := m.peak_spec p zero_le_one z
  rw [one_mul] at hx
  obtain ⟨y,hy,ha'⟩ := hn (x+t z.1) (by simpa only [← m.shift x 0 (t z.1),zero_add,one_mul] using hx)
  have hd : dist (y-t z.1) x ≤ 2*(w*z.1) := by
    rw [← m.shift _ _ (t z.1),sub_add_cancel,dist_comm]
    linarith only [hy,dist_nonneg (x:=x+t z.1) (y:=y)]
  have hxy := hz _ x hd (Or.inr hx)
  rw [sub_add_cancel] at hxy
  linarith only [he,hxy,ha']

end
end FiniteRange.Games.TranslateModel
