import FiniteRange.Games.Assembly.LineIndependent
import FiniteRange.Games.Assembly.LineLater

/-! L8. A failure of the exterior tests witnesses an error on a
proportional interval at an age at least τγR. -/
open Set MeasureTheory Filter FiniteRange.Shared
namespace FiniteRange.Games
noncomputable section
variable {I J Ω : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def LineBoxGood (q : I→J→ℤ) (f : PayoffField ℤ I J) (rule : Rule)
    (h : ℝ→ℝ) (A B ε : ℝ) (t : ℕ) : Prop :=
  ∀ (x : ℤ) (p : ℝ), |(x:ℝ)|≤A*t → |p|≤B →
    |((latticeGame q f).tilt (fun z : ℤ => p*(z:ℝ))).average rule t x-h p|≤ε

def LineBoxLimit (μ : Measure Ω) (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (rule : Rule)
    (h : ℝ→ℝ) : Prop := ∀ᵐ ω ∂μ, ∀ A B ε : ℝ, 0<A → 0<B → 0<ε →
      ∀ᶠ n in atTop, LineBoxGood q (g ω) rule h A B ε n

def LineBoxPower (μ : Measure Ω) (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (rule : Rule)
    (h : ℝ→ℝ) (i : ℕ) : Prop := ∀ A B ε : ℝ, 0<A → 0<B → 0<ε →
      (TailKind.strong i).small atTop Nat.cast
        (fun n => μ.real {ω | ¬LineBoxGood q (g ω) rule h A B ε n})

def LineExteriorPower (μ : Measure Ω) (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J)
    (rule : Rule) (h : ℝ→ℝ) (D : ℝ) (i : ℕ) : Prop :=
  ∀ A ξ γ τ : ℝ, 0<A → 0<ξ → 0<γ → 0<τ →
    LogTail i (fun R => μ.real (lineExteriorBad q g rule h D A ξ γ τ R))

omit [MeasurableSpace Ω] in
theorem lineExteriorBad_late (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (rule : Rule)
    (h : ℝ→ℝ) (D A ξ γ R : ℝ) {τ : ℝ} (hτ : 0<τ) :
    lineExteriorBad q g rule h D A ξ γ τ R ⊆
      {ω | ∃ t : ℕ, τ*γ*R≤t ∧ ¬LineBoxGood q (g ω) rule h (1/τ) A ξ t} := by
  intro ω hw
  by_contra! hno
  apply hw
  intro x p t hp hx ht _ _
  have hh : LineBoxGood q (g ω) rule h (1/τ) A ξ t := by
    by_contra hfail
    exact hno ⟨t,by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hx hτ.le).trans ht,hfail⟩
  apply hh x p _ hp
  rwa [div_mul_eq_mul_div,one_mul,le_div_iff₀ hτ,mul_comm]

theorem LineBoxLimit.exterior {q : I→J→ℤ} {g : Ω→PayoffField ℤ I J} {rule : Rule}
    {h : ℝ→ℝ} (hl : LineBoxLimit μ q g rule h) (hg : Measurable g) (D : ℝ) :
    LineExteriorPower μ q g rule h D 0 := by
  intro A ξ γ τ hA hξ hγ hτ
  apply line_vanishing_error (lineExteriorBad q g rule h D A ξ γ τ)
  · exact fun R => (hg (line_exterior_closed q rule h D A ξ γ τ R).measurableSet).compl
  filter_upwards [hl] with ω hw
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hw (1/τ) A ξ (by positivity) hA hξ)
  filter_upwards [eventually_ge_atTop ((n:ℝ)/(τ*γ))] with R hr he
  obtain ⟨t,ht,hfail⟩ := lineExteriorBad_late q g rule h D A ξ γ R hτ he
  have hnt := ((div_le_iff₀' (mul_pos hτ hγ)).mp hr).trans ht
  exact hfail (hn t (by exact_mod_cast hnt))

theorem LineBoxPower.exterior {q : I→J→ℤ} {g : Ω→PayoffField ℤ I J} {rule : Rule}
    {h : ℝ→ℝ} {i : ℕ} (hp : LineBoxPower μ q g rule h i) (D : ℝ) :
    LineExteriorPower μ q g rule h D (i+1) := by
  intro A ξ γ τ hA hξ hγ hτ
  have hl := line_later_power (μ:=μ)
    (fun t => {ω | ¬LineBoxGood q (g ω) rule h (1/τ) A ξ t}) i
    (hp (1/τ) A ξ (by positivity) hA hξ)
  apply (hl.rescale (mul_pos hτ hγ) one_pos).mono
  filter_upwards with R
  rw [Real.rpow_one]
  exact measureReal_mono (lineExteriorBad_late q g rule h D A ξ γ R hτ)

end
end FiniteRange.Games
