import Mathlib.Analysis.Real.Sqrt
import FiniteRange.Games.Assembly.FairCrossing
import FiniteRange.Games.Assembly.LineCorrectorPatch

/-! L9's two possible left geometries. In the nonzero symmetric jump
case, a point under the corrector in every strip controls every left
height. In the zero-displacement case, bounded successive drops give
linear growth, or the last excessive drop gives a controlled left edge. -/
namespace FiniteRange.Games
noncomputable section

/-- A point below the steep corrector in each length-D strip forces
height control on the whole smaller left interval. -/
theorem left_height_from_strips (W Φ : ℤ→ℝ) {D k : ℤ} (hD : 0<D) (hk : 0<k)
    {R ω C C' : ℝ} (hR : 1≤R) (hC : 0≤C) (hC' : 0≤C')
    (hsize : 2*(D:ℝ)+2*(k:ℝ)≤ω*R)
    (horder : ∀ x z : ℤ, k≤z-x → W z-W x≤C*((z-x:ℤ):ℝ))
    (hΦ : ∀ x : ℤ, -(2*ω*R)≤(x:ℝ) → x≤k+D → Φ x≤C'*(|(x:ℝ)|+Real.sqrt R))
    (hstrips : ∀ t : ℤ, 2*D+k≤t → (t:ℝ)≤2*ω*R →
      ∃ z : ℤ, -t≤z ∧ z< -t+D ∧ W z≤Φ z) :
    ∃ C₁ : ℝ, 0≤C₁ ∧ ∀ x : ℤ, -(ω*R)≤(x:ℝ) → x<k → W x≤C₁*(|(x:ℝ)|+Real.sqrt R) := by
  let C₁ := C'+C'*(2*(D:ℝ)+2*(k:ℝ))+C*(2*(D:ℝ)+3*(k:ℝ))
  have hC₁ : 0≤C₁ := by dsimp [C₁]; positivity
  refine ⟨C₁,hC₁,?_⟩
  intro x hx hxk
  let t := 2*D+2*k+max 0 (-x)
  have ht₁ : 2*D+k≤t := by dsimp [t]; omega
  have hmax : ((max 0 (-x):ℤ):ℝ)≤ω*R := by
    rw [Int.cast_max,Int.cast_zero,Int.cast_neg]
    exact max_le (le_trans (by positivity) hsize) (by linarith only [hx])
  have ht₂ : (t:ℝ)≤2*ω*R := by dsimp [t]; push_cast at *; linarith only [hsize,hmax]
  obtain ⟨z,hz₁,hz₂,hzW⟩ := hstrips t ht₁ ht₂
  have hzx₁ : k≤x-z := by dsimp [t] at *; omega
  have hzx₂ : x-z≤2*D+3*k := by dsimp [t] at *; omega
  have hz0 : z≤0 := by omega
  have hzabs : |(z:ℝ)|≤|(x:ℝ)|+2*(D:ℝ)+2*(k:ℝ) := by
    rw [abs_of_nonpos (by exact_mod_cast hz0)]
    have hh : -(z:ℝ)≤(t:ℝ) := by exact_mod_cast (by omega : -z≤t)
    have ht' : (t:ℝ)≤2*(D:ℝ)+2*(k:ℝ)+|(x:ℝ)| := by
      dsimp [t]
      push_cast
      linarith [max_le (abs_nonneg (x:ℝ)) (neg_le_abs (x:ℝ))]
    linarith
  have hΦz := hΦ z (by linarith only [ht₂, show -(t:ℝ)≤z by exact_mod_cast hz₁]) (by omega)
  have hWz := horder z x hzx₁
  have hd : ((x-z:ℤ):ℝ)≤2*(D:ℝ)+3*(k:ℝ) := by exact_mod_cast hzx₂
  have hsqrt : 1≤Real.sqrt R := by simpa using Real.sqrt_le_sqrt hR
  have hsum : W x≤ C'*(|(x:ℝ)|+Real.sqrt R) +
      C'*(2*(D:ℝ)+2*(k:ℝ))+C*(2*(D:ℝ)+3*(k:ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_left hzabs hC',mul_le_mul_of_nonneg_left hd hC]
  dsimp [C₁]
  nlinarith [mul_le_mul_of_nonneg_left (show 1≤|(x:ℝ)|+Real.sqrt R by linarith only [hsqrt,abs_nonneg (x:ℝ)])
    (show 0≤C'*(2*(D:ℝ)+2*(k:ℝ))+C*(2*(D:ℝ)+3*(k:ℝ)) by positivity)]

/-- Consecutive bounded drops telescope from the origin to every left
site. Only the bonds between x and zero are used. -/
theorem height_from_unit_drops (W : ℤ→ℝ) {B : ℝ} (hW0 : W 0=0) (n : ℕ)
    (h : ∀ z : ℤ, -(n:ℤ)≤z → z<0 → W z-W (z+1)≤B) : W (-(n:ℤ))≤B*(n:ℝ) := by
  induction n with
  | zero => simp [hW0]
  | succ n ih =>
    have hh := ih (fun z hz hz' => h z (by omega) hz')
    have hdrop := h (-(n+1:ℕ)) (by omega) (by omega)
    rw [Nat.cast_succ,show -((n:ℤ)+1)+1=-(n:ℤ) by omega] at hdrop
    push_cast
    linarith

/-- The zero displacement case: either all drops on the left interval
are controlled or the greatest exceptional offset gives a finite left
boundary. Every later drop is small. -/
theorem last_excessive_drop (W : ℤ→ℝ) {B : ℝ} (hW0 : W 0=0) (N : ℕ) :
    (∀ n≤N, W (-(n:ℤ))≤B*(n:ℝ)) ∨
    ∃ x : ℤ, -(N:ℤ)≤x ∧ x<0 ∧ B<W x-W (x+1) ∧
      ∀ n : ℕ, x< -(n:ℤ) → W (-(n:ℤ))≤B*(n:ℝ) := by
  classical
  let E := (Finset.Ico (-(N:ℤ)) 0).filter (fun x => B<W x-W (x+1))
  by_cases hE : E.Nonempty
  · let x := E.max' hE
    have hx := Finset.max'_mem E hE
    have hx' := Finset.mem_filter.mp hx
    have hxI := Finset.mem_Ico.mp hx'.1
    refine Or.inr ⟨x,hxI.1,hxI.2,hx'.2,?_⟩
    intro n hn
    apply height_from_unit_drops W hW0 n
    intro z hz hz'
    by_contra! hh
    have hzmem : z∈E := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,hz'⟩,hh⟩
    exact (not_lt_of_ge (Finset.le_max' E z hzmem)) (by omega)
  · refine Or.inl (fun n hn => height_from_unit_drops W hW0 n ?_)
    intro z hz hz'
    by_contra! hh
    exact hE ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,hz'⟩,hh⟩⟩

end
end FiniteRange.Games
