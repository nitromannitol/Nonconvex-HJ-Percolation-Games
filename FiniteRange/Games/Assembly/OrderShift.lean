import FiniteRange.Games.Assembly.OrderedVertex

/-! H2–H3. Deterministic shifts placing every nearby displacement in
the ordering cone. The lattice only needs a bounded covering radius. -/
open Set Filter Metric
namespace FiniteRange.Games
noncomputable section
variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [AddCommGroup X] [MetricSpace X]

def CoversSpace (pos : X →+ E) : Prop :=
  ∃ B : ℝ, ∀ v : E, ∃ x, ‖pos x-v‖ ≤ B

private theorem short_cone (b : Module.Basis ι ℝ E) :
    ∃ v : E, ∃ a : ℝ, 0 < a ∧ ∀ (s : ℝ), 0 < s →
      ∀ z : E, ‖z-s • v‖ < a*s → ‖z‖ ≤ s ∧ ∀ i, 0 ≤ b.coord i z := by
  classical
  obtain ⟨v,a,ha,h⟩ := ordered_vertex_shift b (le_refl (0:ℝ)) (le_refl (0:ℝ)) zero_lt_one
  refine ⟨v,a,ha,fun s hs z hz => ?_⟩
  let W := fun x : E => if ∀ i, 0 ≤ b.coord i x then (0:ℝ) else s
  have hW : ∀ x : E, (∀ i, 0 ≤ b.coord i (id x-0)) → ‖id x-0‖ ≤ s →
      W x ≤ 0+0*‖id x-0‖ := by
    intro x hx _
    simp only [id_eq,sub_zero] at hx
    rw [show W x = 0 from if_pos hx,zero_mul,add_zero]
  have hh := (h id 0 W hs le_rfl (by positivity : 0 ≤ 1*s/8) hW).2 z
    (by simpa using hz)
  simp only [id_eq,sub_zero] at hh
  refine ⟨hh.1,?_⟩
  by_contra hn
  have hbad := hh.2
  rw [show W z = s from if_neg hn] at hbad
  linarith only [hs,hbad]

theorem order_shift (pos : X →+ E) (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    (hcover : CoversSpace pos) (b : Module.Basis ι ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∃ t : X,
      ∀ x y : X, dist x y ≤ 2*(w*n) →
        dist (x+t) y ≤ δ*n ∧ ∀ i, 0 ≤ b.coord i (pos (x+t)-pos y) := by
  obtain ⟨B,hB⟩ := hcover
  obtain ⟨v,a,ha,h⟩ := short_cone b
  let w := min 1 (a*δ/4)
  have hw : 0 < w := by unfold w; positivity
  refine ⟨w,hw,min_le_left _ _,?_⟩
  have ht : Tendsto (fun n : ℕ => w*n) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hw).mpr tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop B),eventually_gt_atTop 0] with n hn hn'
  obtain ⟨t,ht⟩ := hB ((δ*n) • v)
  refine ⟨t,fun x y hxy => ?_⟩
  rw [hdist] at hxy ⊢
  apply h (δ*n) (by positivity)
  rw [map_add,show pos x+pos t-pos y-(δ*n) • v = (pos x-pos y)+(pos t-(δ*n) • v) by abel]
  apply lt_of_le_of_lt (norm_add_le _ _)
  have hbound := mul_le_mul_of_nonneg_right (show w ≤ a*δ/4 from min_le_right _ _)
    (Nat.cast_nonneg (α := ℝ) n)
  change B < w*n at hn
  linarith only [hn,hxy,ht,hbound,mul_pos hw (show 0 < (n:ℝ) by positivity)]

end
end FiniteRange.Games
