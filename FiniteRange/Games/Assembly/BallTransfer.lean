import FiniteRange.Games.Assembly.BallLevels
import FiniteRange.Games.Assembly.RayBound
import FiniteRange.Shared.CompactTail

/-! H2/H11. Exact transfer from the unit proportional ball to any fixed
larger multiple and simultaneous short-horizon tests on a compact tilt set. -/
open Filter Set MeasureTheory
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem hit_enlarge (p : X →+ ℝ) {A : ℝ} (hA : 1 ≤ A)
    {B : Set ℝ} (hb : MeasurableSet B) {r : TailKind}
    (h : r.small atTop Nat.cast (fun n : ℕ => μ.real (m.hit p n n B 0))) :
    r.small atTop Nat.cast (fun n : ℕ => μ.real (m.hit p n (A*n) B 0)) := by
  have ha := zero_lt_one.trans_le hA
  have hc := zero_lt_one.trans_le (netConstant_one d)
  have he : r.small atTop Nat.cast
      (fun n : ℕ => netConstant d * A^d * μ.real (m.hit p n n B 0)) := by
    simpa only [Real.rpow_zero,mul_one] using h.log_cost tendsto_natCast_atTop_atTop
      (fun _ => measureReal_nonneg) (mul_pos hc (pow_pos ha d)) (le_refl (0:ℝ))
  apply r.horizons.mono _ he
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨F,hcard,hnet⟩ := double_net m.embed m.iso (0:X)
    (by positivity : 0 < (n:ℝ)) hA (rfl : A*(n:ℝ) = _)
  refine (cover_probability (E := m.hit p n n B) F ?_
    (fun a _ => (m.hit_law p n n hb a).le)).trans (mul_le_mul_of_nonneg_right hcard measureReal_nonneg)
  rintro ω ⟨x,hx,hb⟩
  obtain ⟨a,ha,hxa⟩ := hnet x (by linarith [dist_nonneg (x:=x) (y:=(0:X))])
  exact ⟨a,ha,x,hxa,hb⟩

omit [IsProbabilityMeasure μ] in
theorem peak_failure (p : X →+ ℝ) (a : ℝ) {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    {ω | a < m.peak p A (n,ω)} = m.hit p n (A*n) (Ioi a) 0 := by
  ext ω
  obtain ⟨x,hx,he,hle⟩ := m.peak_spec p hA (n,ω)
  exact ⟨fun h => ⟨x,hx,lt_of_lt_of_eq h he⟩,fun ⟨y,hy,hb⟩ => lt_of_lt_of_le hb (hle y hy)⟩

theorem above_level (pos : X →+ E) (p : E) {r : TailKind}
    {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    {A c : ℝ} (hA : 1 ≤ A) (hc : m.level pos r p < c) :
    r.small atTop Nat.cast (fun n : ℕ =>
      μ.real (m.hit (projectedPotential pos p) n (A*n) (Ioi c) 0)) := by
  have ht := (m.peak_tail (projectedPotential pos p) zero_le_one h r.horizons).upper_eventually hc
  have hb := (r.horizons.upper_iff μ).mp ht
  simp_rw [m.peak_failure _ c zero_le_one,one_mul] at hb
  exact m.hit_enlarge _ hA measurableSet_Ioi hb

theorem high_small (pos : X →+ E) (p : E) {r : TailKind}
    {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    {c : ℝ} (hc : m.level pos r p < c) :
    r.small atTop Nat.cast (m.highProb (projectedPotential pos p) c) := by
  obtain ⟨a,ha,ha'⟩ := exists_between hc
  apply r.horizons.mono _ (m.above_level pos p h m.one_le ha)
  exact Eventually.of_forall fun n => measureReal_mono
    (fun _ ⟨x,hx,hb⟩ => ⟨x,hx,ha'.trans_le hb⟩) (measure_ne_top μ _)

theorem compact_above (pos : X →+ E) (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {r : TailKind} {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    {A c : ℝ} (hA : 1 ≤ A) {Q : Set E} (hQ : IsCompact Q)
    (hc : ∀ p ∈ Q, m.level pos r p < c) :
    r.small atTop Nat.cast (fun n : ℕ => μ.real (m.shortFailure pos Q n (A*n) c)) := by
  letI := isCompact_iff_compactSpace.mp hQ
  let Y := fun p : Q => m.peak (projectedPotential pos p.val) A
  have hA' := zero_le_one.trans hA
  have ht (p : Q) : TailBound (r.horizons.good μ) (Y p) := m.peak_tail _ hA' h _
  have hu (p : Q) : upper (r.horizons.good μ) (Y p) < c := by
    obtain ⟨b,hb,hb'⟩ := exists_between (hc p p.property)
    refine lt_of_le_of_lt ((ht p).upper_le ?_) hb'
    rw [r.horizons.upper_iff μ]
    unfold Y
    simp_rw [m.peak_failure _ b hA']
    exact m.above_level pos p h hA hb
  have ha := compact_upper ht (f := fun _ => c) continuous_const hu
    ((m.peak_lip pos hdist hA' r.horizons).mono
      (fun _ hh (p q : Q) => hh p.val q.val))
  apply r.horizons.mono _ ((r.horizons.eventually_iff μ
    (P := fun n ω => ∀ p : Q, Y p (n,ω) < c)).mp ha)
  refine Eventually.of_forall fun n => measureReal_mono ?_ (measure_ne_top μ _)
  rintro ω ⟨x,hx,p,hp,hv⟩ hall
  obtain ⟨_,_,_,hle⟩ := m.peak_spec (projectedPotential pos p) hA' (n,ω)
  exact (hall ⟨p,hp⟩).not_ge (hv.le.trans (hle x hx))

end
end FiniteRange.Games.TranslateModel
