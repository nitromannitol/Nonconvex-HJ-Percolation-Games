import FiniteRange.Games.Assembly.TriangularCorrection
import FiniteRange.Games.Assembly.LineSupremum
import FiniteRange.Games.Assembly.SteepTie
import Mathlib.Data.Int.Interval

/-! L9's one-sided correctors. The positive baseline makes the gradient
strictly steep. The interval suprema give the signed unit curvature,
which triangular summation transfers simultaneously to every jump
residue. The supplied negative-mean bounds ensure these suprema are
finite; no probability input is used in this deterministic construction. -/
open scoped BigOperators
namespace FiniteRange.Games
noncomputable section

/-- Primitive with U(x)−U(x+1)=d(x), normalized by U(0)=0. -/
def linePrimitive (d : ℤ → ℝ) : ℤ → ℝ
  | .ofNat n => -(∑ i ∈ Finset.range n, d (i:ℤ))
  | .negSucc n => ∑ i ∈ Finset.range (n+1), d (.negSucc i)

theorem linePrimitive_drop (d : ℤ → ℝ) (z : ℤ) :
    linePrimitive d z-linePrimitive d (z+1)=d z := by
  cases z with
  | ofNat n =>
    rw [show Int.ofNat n+1=Int.ofNat (n+1) by rfl]
    simp only [linePrimitive,Finset.sum_range_succ,Int.ofNat_eq_natCast]
    ring
  | negSucc n =>
    cases n with
    | zero => simp [linePrimitive]
    | succ n =>
      rw [show Int.negSucc (n+1)+1=Int.negSucc n by omega]
      simp only [linePrimitive,Finset.sum_range_succ]
      ring

/-- Normalize the primitive plus the bounded smoothing correction at a
specified anchor. A sufficiently large baseline ensures strict steepness. -/
theorem normalized_steep_potential (Y ψ : ℤ → ℝ) {M B : ℝ}
    (hY : ∀ z, 0 ≤ Y z) (hψ : ∀ z, |ψ z| ≤ B) (x₀ : ℤ) (c₀ : ℝ) :
    ∃ U Φ : ℤ → ℝ, (∀ z, Φ z=U z+ψ z) ∧ Φ x₀=c₀ ∧
      (∀ z, U z-U (z+1)=2*M+2*B+1+Y z) ∧ ∀ z, 2*M < Φ z-Φ (z+1) := by
  let d := fun z => 2*M+2*B+1+Y z
  let U := fun z => linePrimitive d z+c₀-linePrimitive d x₀-ψ x₀
  let Φ := fun z => U z+ψ z
  have hd (z : ℤ) : U z-U (z+1)=d z := by
    dsimp [U]
    linarith [linePrimitive_drop d z]
  refine ⟨U,Φ,fun _ => rfl,by dsimp [Φ,U]; ring,hd,?_⟩
  intro z
  have h₁ := (abs_le.mp (hψ z)).1
  have h₂ := (abs_le.mp (hψ (z+1))).2
  dsimp [Φ,d] at hd ⊢
  linarith [hd z,hY z]

/-- The right-oriented negative-mean excess supplies a steep
super-corrector in the paper's sign convention SΦ≥Φ−b'. -/
theorem right_line_corrector (A Abar ψ X : ℤ → ℝ) {M B b : ℝ} {a : ℕ} (ha : 0<a)
    (hψ : ∀ z, |ψ z| ≤ B) (hψlap : ∀ z, lineLap (a:ℤ) ψ z=A z-Abar z)
    (hX : ∀ z i : ℤ, |i|<a → 2*(Abar (z+i)-b)/(a:ℝ)^2 ≤ X z)
    (hb : ∀ z, BddAbove (Set.range fun n => rightIntervalSum X n z))
    (x₀ : ℤ) (c₀ : ℝ) :
    ∃ Φ : ℤ → ℝ, Φ x₀=c₀ ∧ (∀ z, 2*M < Φ z-Φ (z+1)) ∧
      ∀ z, A z-b ≤ lineLap (a:ℤ) Φ z := by
  let Y := rightIntervalPeak X
  obtain ⟨U,Φ,hΦ,hanchor,hdrop,hsteep⟩ := normalized_steep_potential (M := M) Y ψ
    (fun z => rightIntervalPeak_nonneg X z (hb z)) hψ x₀ c₀
  let d := fun z => 2*M+2*B+1+Y z
  have hd : ∀ z, d z=U z-U (z+1) := fun z => (hdrop z).symm
  refine ⟨Φ,hanchor,hsteep,fun z => ?_⟩
  have hcurv : ∀ i : ℤ, |i|<a → 2*(Abar z-b)/(a:ℝ)^2 ≤ d (z+i-1)-d (z+i) := by
    intro i hi
    have h := hX (z+i) (-i) (by simpa [abs_neg] using hi)
    rw [show z+i+-i=z by ring] at h
    have hh := rightIntervalPeak_gain X hb (z+i)
    change X (z+i) ≤ Y (z+i-1)-Y (z+i) at hh
    dsimp [d]
    linarith
  have hU := large_step_lap_lower U d hd ha z (Abar z-b) hcurv
  have he : lineLap (a:ℤ) Φ z = lineLap (a:ℤ) U z+lineLap (a:ℤ) ψ z := by
    simp only [lineLap,hΦ]
    ring
  rw [he,hψlap]
  linarith

/-- The left-oriented negative-mean excess supplies a steep
sub-corrector SΦ≤Φ−k₁. -/
theorem left_line_corrector (A Abar ψ X : ℤ → ℝ) {M B k₁ : ℝ} {a : ℕ} (ha : 0<a)
    (hψ : ∀ z, |ψ z| ≤ B) (hψlap : ∀ z, lineLap (a:ℤ) ψ z=A z-Abar z)
    (hX : ∀ z i : ℤ, |i|<a → 2*(k₁-Abar (z+i))/(a:ℝ)^2 ≤ X z)
    (hb : ∀ z, BddAbove (Set.range fun n => leftIntervalSum X n z))
    (x₀ : ℤ) (c₀ : ℝ) :
    ∃ Φ : ℤ → ℝ, Φ x₀=c₀ ∧ (∀ z, 2*M < Φ z-Φ (z+1)) ∧
      ∀ z, lineLap (a:ℤ) Φ z ≤ A z-k₁ := by
  let Y := leftIntervalPeak X
  obtain ⟨U,Φ,hΦ,hanchor,hdrop,hsteep⟩ := normalized_steep_potential (M := M) Y ψ
    (fun z => leftIntervalPeak_nonneg X z (hb z)) hψ x₀ c₀
  let d := fun z => -(2*M+2*B+1+Y z)
  have hd : ∀ z, d z=(-U z)-(-U (z+1)) := by intro z; dsimp [d]; linarith [hdrop z]
  refine ⟨Φ,hanchor,hsteep,fun z => ?_⟩
  have hcurv : ∀ i : ℤ, |i|<a → 2*(k₁-Abar z)/(a:ℝ)^2 ≤ d (z+i-1)-d (z+i) := by
    intro i hi
    have h := hX (z+i) (-i) (by simpa [abs_neg] using hi)
    rw [show z+i+-i=z by ring] at h
    have hh := leftIntervalPeak_gain X hb (z+i)
    change X (z+i) ≤ Y (z+i)-Y (z+i-1) at hh
    dsimp [d]
    linarith
  have hU := large_step_lap_lower (fun z => -U z) d hd ha z (k₁-Abar z) hcurv
  have he : lineLap (a:ℤ) Φ z = lineLap (a:ℤ) U z+lineLap (a:ℤ) ψ z := by
    simp only [lineLap,hΦ]
    ring
  have hen : lineLap (a:ℤ) (fun z => -U z) z = -lineLap (a:ℤ) U z := by unfold lineLap; ring
  rw [hen] at hU
  rw [he,hψlap]
  linarith

end
end FiniteRange.Games
