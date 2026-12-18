import FiniteRange.Games.Assembly.RingClasses
import FiniteRange.Games.Assembly.LevelPair

/-! H8. The low set is defined with the unit proportional ball.
At every such slope each equal pair of earlier thresholds is at most b. -/
open MeasureTheory Filter Set
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (pos : X →+ E)

def Low (b : ℝ) (p : E) : Prop :=
  ∀ᶠ z in (vanishing (atTop : Filter ℕ)).good μ,
    m.peak (projectedPotential pos p) 1 z ≤ b

theorem weak_good (r : TailKind) :
    (vanishing (atTop : Filter ℕ)).good μ ≤ r.horizons.good μ :=
  Rate.good_mono (fun _ h => fun _ hδ =>
    TailKind.small.vanish (r := r) h tendsto_natCast_atTop_atTop hδ)

theorem low_floor {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    {p : E} {b : ℝ} (hp : m.Low pos b p) (r : TailKind) : m.floorLevel pos r p ≤ b := by
  apply le_trans (m.order pos r p h).2.1
  by_contra! hh
  obtain ⟨a,ha,ha'⟩ := exists_between hh
  have ht := (m.point_tail (projectedPotential pos p) h r.horizons).lower_eventually ha'
  obtain ⟨z,hz,hz'⟩ := ((ht.filter_mono (weak_good r)).and hp).exists
  obtain ⟨_,_,_,hle⟩ := m.peak_spec (projectedPotential pos p) zero_le_one z
  exact ha.not_ge (hz.trans ((hle 0 (by simp)).trans hz'))

theorem low_of_upper {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    {p : E} {b : ℝ} {r : TailKind} (hp : m.level pos r p < b) : m.Low pos b p :=
  ((m.peak_tail (projectedPotential pos p) zero_le_one h r.horizons).upper_eventually hp).filter_mono
    (weak_good r)

theorem low_of_active [FiniteDimensional ℝ E] (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (hd : Dense {q | m.reverse.LowBall (projectedPotential pos q)})
    {p : E} {b : ℝ} {r : TailKind} (ha : Active (m.floorLevel pos r) p)
    (hp : m.floorLevel pos r p < b) : m.Low pos b p := by
  unfold Low
  filter_upwards [m.active_floor pos hdist hM h hd ha (sub_pos.mpr hp)] with z hz
  obtain ⟨x,hx,he,_⟩ := m.peak_spec (projectedPotential pos p) zero_le_one z
  rw [one_mul] at hx
  rw [he]
  linarith only [(abs_lt.mp (hz x hx)).2]

theorem low_enlarge {p : E} {b : ℝ} (hp : m.Low pos b p) {A : ℝ} (hA : 1 ≤ A) :
    (vanishing atTop).small (fun n : ℕ =>
      μ.real (m.hit (projectedPotential pos p) n (A*n) (Ioi b) 0)) := by
  have h := ((vanishing (atTop : Filter ℕ)).upper_iff μ).mp hp
  simp_rw [m.peak_failure _ b zero_le_one,one_mul] at h
  have hc := zero_lt_one.trans_le (netConstant_one d)
  have ha := zero_lt_one.trans_le hA
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,h _ (div_pos hε (mul_pos hc (pow_pos ha d)))] with n hn ht
  obtain ⟨F,hcard,hnet⟩ := double_net m.embed m.iso (0:X)
    (by positivity : 0 < (n:ℝ)) hA (rfl : A*(n:ℝ) = _)
  let P := projectedPotential pos p
  refine lt_of_le_of_lt ((cover_probability (E := m.hit P n n (Ioi b)) F ?_
    (fun a _ => (m.hit_law P n n measurableSet_Ioi a).le)).trans
    (mul_le_mul_of_nonneg_right hcard measureReal_nonneg)) ?_
  · rintro ω ⟨x,hx,hb⟩
    obtain ⟨a,ha,hxa⟩ := hnet x (by linarith only [hx,dist_nonneg (x:=x) (y:=(0:X))])
    exact ⟨a,ha,x,hxa,hb⟩
  · rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp ht

end
end FiniteRange.Games.TranslateModel
