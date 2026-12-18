import FiniteRange.Games.Assembly.ActiveBall

/-! H2–H3. Simultaneous tests on deterministic nets with a bounded
number of sites. Centers need not be at the origin. -/
open MeasureTheory Filter Set Metric
namespace FiniteRange.Games
open FiniteRange.Shared
noncomputable section

private theorem fixed_cost {R : Rate (atTop : Filter ℕ)} {f : ℕ → ℝ}
    (hf : R.small f) (hn : ∀ n, 0 ≤ f n) (A : ℝ) :
    R.small (fun n => A*f n) := by
  obtain ⟨N,hN⟩ := exists_nat_gt A
  apply R.mono (g := fun n => (N:ℝ)*f n)
    (Eventually.of_forall fun n => mul_le_mul_of_nonneg_right hN.le (hn n))
  clear hN
  induction N with
  | zero => simpa using R.zero
  | succ k ih => simpa [add_mul] using R.add ih hf

namespace TranslateModel
variable {X I J Ω : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) {R : Rate (atTop : Filter ℕ)}

include m in
theorem net_good {A w : ℝ} (hw : 0 < w) (hwA : w ≤ A)
    (z : ℕ → X) (P : ℕ → Ω → X → Prop)
    (hP : ∀ n x, μ.real {ω | ¬ P n ω x} ≤ μ.real {ω | ¬ P n ω 0})
    (h : ∀ᶠ t in R.good μ, P t.1 t.2 0) :
    ∀ᶠ t in R.good μ, ∀ x, dist x (z t.1) ≤ A*t.1 →
      ∃ y, dist x y ≤ w*t.1 ∧ P t.1 t.2 y := by
  rw [R.eventually_iff μ (P := fun n ω => P n ω 0)] at h
  have hh := fixed_cost h (fun _ => measureReal_nonneg) (netConstant d * (A/w)^d)
  apply R.mono _ hh
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨F,hF,hnet⟩ := double_net m.embed m.iso (z n)
    (by positivity : 0 < w*n) ((one_le_div hw).mpr hwA)
    (show A*n = A/w*(w*n) by field_simp)
  refine (cover_probability (E := fun y => {ω | ¬ P n ω y}) F ?_ (fun y _ => hP n y)).trans
    (mul_le_mul_of_nonneg_right hF measureReal_nonneg)
  intro ω hbad
  by_contra hnone
  apply hbad
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hnet x (by linarith only [hx,dist_nonneg (x:=x) (y:=z n)])
  exact ⟨y,hxy,by by_contra hn; exact hnone ⟨y,hy,hn⟩⟩

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem hit_net (p : X →+ ℝ) {w A k : ℝ} (hw : 0 < w) (hwA : w ≤ A)
    (z : ℕ → X) (h : ∀ᶠ t in R.good μ, t.2 ∈ m.hit p t.1 (w*t.1) (Ici k) 0) :
    ∀ᶠ t in R.good μ, ∀ x, dist x (z t.1) ≤ A*t.1 →
      ∃ y, dist x y ≤ 2*(w*t.1) ∧ k ≤ m.mean p t.1 y t.2 := by
  have hh := m.net_good hw hwA z (fun n ω a => ω ∈ m.hit p n (w*n) (Ici k) a)
    (R := R) (by
      intro n a
      change μ.real (m.hit p n (w*n) (Ici k) a)ᶜ ≤ μ.real (m.hit p n (w*n) (Ici k) 0)ᶜ
      rw [measureReal_compl (m.hit_measurable _ _ _ measurableSet_Ici _),
        measureReal_compl (m.hit_measurable _ _ _ measurableSet_Ici _),
        m.hit_law p n _ measurableSet_Ici a]) h
  filter_upwards [hh] with t ht
  intro x hx
  obtain ⟨a,ha,y,hy,hv⟩ := ht x hx
  rw [dist_comm y a] at hy
  exact ⟨y,by linarith only [ha,hy,dist_triangle x a y],hv⟩

theorem point_net (p : X →+ ℝ) {w A k : ℝ} (hw : 0 < w) (hwA : w ≤ A)
    (z : ℕ → X) (h : ∀ᶠ t in R.good μ, m.mean p t.1 0 t.2 ≤ k) :
    ∀ᶠ t in R.good μ, ∀ x, dist x (z t.1) ≤ A*t.1 →
      ∃ y, dist x y ≤ w*t.1 ∧ m.mean p t.1 y t.2 ≤ k := by
  apply m.net_good hw hwA z (fun n ω a => m.mean p n a ω ≤ k) _ h
  intro n a
  simp only [not_le]
  apply le_of_eq
  have he (b : X) : m.hit p n 0 (Ioi k) b = {ω | k < m.mean p n b ω} := by
    ext ω
    simp [hit,dist_le_zero]
  simpa only [he] using m.hit_law p n 0 (measurableSet_Ioi (a:=k)) a

end TranslateModel
end
end FiniteRange.Games
