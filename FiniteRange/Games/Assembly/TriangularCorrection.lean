import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! L9 triangular correction. A symmetric block is enlarged by its two
endpoints; the sum of all shorter blocks is the triangular potential.
These recurrences prove the exact second-difference identity without
assuming regularity of the integer-site field. -/
open scoped BigOperators
namespace FiniteRange.Games
noncomputable section

def lineLap (a : ℤ) (F : ℤ → ℝ) (z : ℤ) := (F (z-a)+F (z+a))/2-F z

def symmetricBlock (a : ℤ) (F : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0,z => F z
  | n+1,z => symmetricBlock a F n z+F (z-((n:ℤ)+1)*a)+F (z+((n:ℤ)+1)*a)

def triangularBlock (a : ℤ) (F : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0,_ => 0
  | n+1,z => triangularBlock a F n z+symmetricBlock a F n z

theorem symmetricBlock_lap (a : ℤ) (F : ℤ → ℝ) (n : ℕ) (z : ℤ) :
    lineLap a (symmetricBlock a F n) z =
      (F (z-((n:ℤ)+1)*a)+F (z+((n:ℤ)+1)*a)-F (z-(n:ℤ)*a)-F (z+(n:ℤ)*a))/2 := by
  induction n with
  | zero => simp [lineLap,symmetricBlock]; ring
  | succ n ih =>
    have he : lineLap a (symmetricBlock a F (n+1)) z =
        lineLap a (symmetricBlock a F n) z +
        (F (z-((n:ℤ)+2)*a)+F (z+(n:ℤ)*a)+F (z-(n:ℤ)*a)+F (z+((n:ℤ)+2)*a))/2 -
        F (z-((n:ℤ)+1)*a)-F (z+((n:ℤ)+1)*a) := by
      simp only [lineLap,symmetricBlock]
      rw [show z-a-((n:ℤ)+1)*a=z-((n:ℤ)+2)*a by ring,
        show z-a+((n:ℤ)+1)*a=z+(n:ℤ)*a by ring,
        show z+a-((n:ℤ)+1)*a=z-(n:ℤ)*a by ring,
        show z+a+((n:ℤ)+1)*a=z+((n:ℤ)+2)*a by ring]
      ring
    rw [he,ih,Nat.cast_succ]
    ring_nf

theorem triangularBlock_lap (a : ℤ) (F : ℤ → ℝ) (n : ℕ) (z : ℤ) :
    lineLap a (triangularBlock a F n) z = (F (z-(n:ℤ)*a)+F (z+(n:ℤ)*a))/2-F z := by
  induction n with
  | zero => simp [lineLap,triangularBlock]
  | succ n ih =>
    have he : lineLap a (triangularBlock a F (n+1)) z =
        lineLap a (triangularBlock a F n) z + lineLap a (symmetricBlock a F n) z := by
      simp only [lineLap,triangularBlock]
      ring
    rw [he,ih,symmetricBlock_lap,Nat.cast_succ]
    ring

theorem symmetricBlock_bound (a : ℤ) (F : ℤ → ℝ) {M : ℝ}
    (_hM : 0 ≤ M) (hF : ∀ x, |F x| ≤ M) (n : ℕ) (z : ℤ) :
    |symmetricBlock a F n z| ≤ M*(2*(n:ℝ)+1) := by
  induction n with
  | zero => simpa [symmetricBlock] using hF z
  | succ n ih =>
    simp only [symmetricBlock,Nat.cast_succ]
    have h₁ := abs_add_le (symmetricBlock a F n z) (F (z-((n:ℤ)+1)*a))
    have h₂ := abs_add_le (symmetricBlock a F n z+F (z-((n:ℤ)+1)*a)) (F (z+((n:ℤ)+1)*a))
    linarith [hF (z-((n:ℤ)+1)*a),hF (z+((n:ℤ)+1)*a)]

theorem triangularBlock_bound (a : ℤ) (F : ℤ → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hF : ∀ x, |F x| ≤ M) (n : ℕ) (z : ℤ) :
    |triangularBlock a F n z| ≤ M*(n:ℝ)^2 := by
  induction n with
  | zero => simp [triangularBlock]
  | succ n ih =>
    simp only [triangularBlock,Nat.cast_succ]
    have hh := abs_add_le (triangularBlock a F n z) (symmetricBlock a F n z)
    nlinarith [symmetricBlock_bound a F hM hF n z]

/-- The average of the endpoints at offsets ±ja, j=1,...,m. -/
def lineAverage (a : ℤ) (F : ℤ → ℝ) (m : ℕ) (z : ℤ) : ℝ :=
  (∑ j ∈ Finset.range m, (F (z-((j:ℤ)+1)*a)+F (z+((j:ℤ)+1)*a)))/(2*(m:ℝ))

/-- The negative average of the triangular blocks. Its Laplacian
cancels F−lineAverage exactly. -/
def lineCorrection (a : ℤ) (F : ℤ → ℝ) (m : ℕ) (z : ℤ) : ℝ :=
  -(∑ j ∈ Finset.range m, triangularBlock a F (j+1) z)/(m:ℝ)

theorem lineCorrection_lap (a : ℤ) (F : ℤ → ℝ) {m : ℕ} (hm : 0 < m) (z : ℤ) :
    lineLap a (lineCorrection a F m) z = F z-lineAverage a F m z := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hsum : ∑ j ∈ Finset.range m, lineLap a (triangularBlock a F (j+1)) z =
      (∑ j ∈ Finset.range m, (F (z-((j:ℤ)+1)*a)+F (z+((j:ℤ)+1)*a)))/2-(m:ℝ)*F z := by
    simp only [triangularBlock_lap,Nat.cast_succ,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]
  have he : lineLap a (lineCorrection a F m) z =
      -(∑ j ∈ Finset.range m, lineLap a (triangularBlock a F (j+1)) z)/(m:ℝ) := by
    simp only [lineLap,lineCorrection,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib]
    ring
  rw [he,hsum,lineAverage]
  field_simp
  ring

theorem lineCorrection_bound (a : ℤ) (F : ℤ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ x, |F x| ≤ M) {m : ℕ} (hm : 0 < m) (z : ℤ) :
    |lineCorrection a F m z| ≤ M*(∑ j ∈ Finset.range m, ((j:ℝ)+1)^2)/(m:ℝ) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold lineCorrection
  rw [abs_div,abs_neg,abs_of_pos hm']
  apply div_le_div_of_nonneg_right _ hm'.le
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => by simpa only [Nat.cast_succ] using triangularBlock_bound a F hM hF (j+1) z)

/-- Telescoping a symmetric block of differences of consecutive slopes. -/
theorem slope_difference_block (d : ℤ → ℝ) (n : ℕ) (z : ℤ) :
    symmetricBlock 1 (fun x => d (x-1)-d x) n z = d (z-(n:ℤ)-1)-d (z+(n:ℤ)) := by
  induction n with
  | zero => simp [symmetricBlock]
  | succ n ih =>
    rw [symmetricBlock,ih,Nat.cast_succ]
    simp only [mul_one]
    rw [show z-((n:ℤ)+1)=z-(n:ℤ)-1 by ring,
      show z-(n:ℤ)-1-1=z-((n:ℤ)+1)-1 by ring,
      show z+((n:ℤ)+1)-1=z+(n:ℤ) by ring]
    ring

/-- The consecutive slope-difference triangular sum equals twice the
step-n Laplacian of the primitive U. -/
theorem slope_difference_triangle (U d : ℤ → ℝ) (hd : ∀ x, d x=U x-U (x+1))
    (n : ℕ) (z : ℤ) :
    triangularBlock 1 (fun x => d (x-1)-d x) n z = U (z-(n:ℤ))+U (z+(n:ℤ))-2*U z := by
  induction n with
  | zero => simp [triangularBlock]; ring
  | succ n ih =>
    rw [triangularBlock,ih,slope_difference_block,hd,hd,Nat.cast_succ]
    rw [show z-(n:ℤ)-1+1=z-(n:ℤ) by ring,
      show z-(n:ℤ)-1=z-((n:ℤ)+1) by ring,
      show z+(n:ℤ)+1=z+((n:ℤ)+1) by ring]
    ring

/-- Every entry in a local symmetric block is above b. -/
theorem symmetricBlock_lower (F : ℤ → ℝ) (b : ℝ) (n : ℕ) (z : ℤ)
    (h : ∀ i : ℤ, |i| ≤ n → b ≤ F (z+i)) :
    b*(2*(n:ℝ)+1) ≤ symmetricBlock 1 F n z := by
  induction n with
  | zero => simpa [symmetricBlock] using h 0 (by simp)
  | succ n ih =>
    have h₀ := ih (fun i hi => h i (hi.trans (by omega)))
    have h₁ := h (-(n:ℤ)-1) (by rw [abs_of_nonpos (by omega)]; omega)
    have h₂ := h ((n:ℤ)+1) (by rw [abs_of_nonneg (by omega)]; omega)
    simp only [symmetricBlock,Nat.cast_succ,mul_one]
    rw [show z-((n:ℤ)+1)=z+(-(n:ℤ)-1) by ring]
    linarith

theorem triangularBlock_lower (F : ℤ → ℝ) (b : ℝ) (n : ℕ) (z : ℤ)
    (h : ∀ i : ℤ, |i| < n → b ≤ F (z+i)) :
    b*(n:ℝ)^2 ≤ triangularBlock 1 F n z := by
  induction n with
  | zero => simp [triangularBlock]
  | succ n ih =>
    have h₁ := ih (fun i hi => h i (by omega))
    have h₂ := symmetricBlock_lower F b n z (fun i hi => h i (by omega))
    simp only [triangularBlock,Nat.cast_succ]
    nlinarith

/-- The triangular weights sum to a². A local lower bound on the
unit slope differences therefore gives the desired step-a Laplacian. -/
theorem large_step_lap_lower (U d : ℤ → ℝ) (hd : ∀ x, d x=U x-U (x+1))
    {a : ℕ} (ha : 0 < a) (z : ℤ) (b : ℝ)
    (hlower : ∀ i : ℤ, |i|<a → 2*b/(a:ℝ)^2 ≤ d (z+i-1)-d (z+i)) :
    b ≤ lineLap (a:ℤ) U z := by
  have ha' : (a:ℝ)^2 ≠ 0 := by positivity
  have hl := triangularBlock_lower (fun x => d (x-1)-d x) (2*b/(a:ℝ)^2) a z hlower
  rw [slope_difference_triangle U d hd,div_mul_cancel₀ _ ha'] at hl
  unfold lineLap
  linarith

end
end FiniteRange.Games
