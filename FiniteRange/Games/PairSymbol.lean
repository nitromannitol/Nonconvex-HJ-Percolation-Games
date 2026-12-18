import FiniteRange.Games.PairComparison

/-! S2/S5: leading pure-tilt bounds from the two one-turn inequalities.
At a zero of the symbol with positive projection on the controlled
direction, the common displacement must be orthogonal to that slope. -/

namespace FiniteRange.Games

noncomputable section

variable {X I J : Type*} [AddCommGroup X]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def pureSymbol (q : I → J → X) (rule : Rule) (p : X →+ ℝ) : ℝ :=
  matrixValue rule (fun i j => -p (q i j))

theorem pure_symbol_pair_bounds (q : I → J → X) (g : X → I → J → ℝ)
    (rule : Rule) (e v : X) (A : X → ℝ) {M : ℝ} (hM : 0≤M)
    (hg : ∀ x i j, |g x i j|≤M) (hA : ∀ x, |A x|≤M)
    (hp : (latticeGame q g).PairBounds rule e v A M) (p : X →+ ℝ) :
    min (p e) (-p v) ≤ pureSymbol q rule p ∧
      pureSymbol q rule p ≤ max (-p e) (-p v) := by
  let G := latticeGame q g
  have hscaled (t : ℝ) (ht : 0≤t) :
      t*min (p e) (-p v)-2*M ≤ t*pureSymbol q rule p ∧
      t*pureSymbol q rule p ≤ t*max (-p e) (-p v)+2*M := by
    let f := fun x => -t*p x
    let pay := fun i j => g 0 i j-t*p (q i j)
    have hT : G.T rule f 0 = matrixValue rule pay := by
      change matrixValue rule (fun i j => 1*g 0 i j+1*f (0+q i j)) = _
      simp [f,pay]
      congr 1
    have hc := hp 0 f
    change min (-M+f (0-e)) (A 0+f (0+v)) ≤ G.T rule f 0 ∧
      G.T rule f 0 ≤ max (M+f (0+e)) (A 0+f (0+v)) at hc
    rw [hT] at hc
    simp only [zero_sub,zero_add,f,map_neg,mul_neg] at hc
    have hlow : t*min (p e) (-p v)-M ≤ matrixValue rule pay := by
      apply le_trans _ hc.1
      apply le_min
      · have h := mul_le_mul_of_nonneg_left (min_le_left (p e) (-p v)) ht
        linarith
      · have h := mul_le_mul_of_nonneg_left (min_le_right (p e) (-p v)) ht
        linarith [(abs_le.mp (hA 0)).1]
    have hhigh : matrixValue rule pay ≤ t*max (-p e) (-p v)+M := by
      apply hc.2.trans
      apply max_le
      · have h := mul_le_mul_of_nonneg_left (le_max_left (-p e) (-p v)) ht
        linarith
      · have h := mul_le_mul_of_nonneg_left (le_max_right (-p e) (-p v)) ht
        linarith [(abs_le.mp (hA 0)).2]
    have he : matrixValue rule (fun i j => -t*p (q i j)) = t*pureSymbol q rule p := by
      have h := matrixValue_affine rule t 0 ht (fun i j => -p (q i j))
      simpa only [mul_neg,neg_mul,add_zero,pureSymbol] using h
    have hpert := matrixValue_abs_sub_le rule (f := pay) (g := fun i j => -t*p (q i j))
      (C := M) (fun i j => by
        change |g 0 i j-t*p (q i j)-(-t*p (q i j))|≤M
        rw [show g 0 i j-t*p (q i j)-(-t*p (q i j))=g 0 i j by ring]
        exact hg 0 i j)
    rw [he] at hpert
    constructor <;> linarith [(abs_le.mp hpert).1,(abs_le.mp hpert).2]
  constructor
  · by_contra! h
    let t := (2*M+1)/(min (p e) (-p v)-pureSymbol q rule p)
    have ht : 0≤t := by dsimp [t]; positivity
    have he : t*(min (p e) (-p v)-pureSymbol q rule p)=2*M+1 := by
      dsimp [t]
      exact div_mul_cancel₀ _ (sub_pos.mpr h).ne'
    nlinarith [(hscaled t ht).1]
  · by_contra! h
    let t := (2*M+1)/(pureSymbol q rule p-max (-p e) (-p v))
    have ht : 0≤t := by dsimp [t]; positivity
    have he : t*(pureSymbol q rule p-max (-p e) (-p v))=2*M+1 := by
      dsimp [t]
      exact div_mul_cancel₀ _ (sub_pos.mpr h).ne'
    nlinarith [(hscaled t ht).2]

/-- At every unit zero in a positively projected controlled direction,
the common jump has zero projection. This follows from the two pure
symbol bounds, with strict inequalities. -/
theorem zero_symbol_common_jump {a b σ : ℝ} (ha : 0<a) (hσ : σ=0)
    (hl : min a (-b)≤σ) (hu : σ≤max (-a) (-b)) : b=0 := by
  rw [hσ] at hl hu
  have h₁ : 0≤b := by
    by_contra! hb
    have h := lt_min ha (by linarith : 0< -b)
    linarith
  have h₂ : b≤0 := by
    by_contra! hb
    have h := max_lt (by linarith : -a<0) (by linarith : -b<0)
    linarith
  linarith

/-- Both exceptional linear losses are positive in a cone around the zero.
There the pure symbol is exactly the common ordinary tilt. -/
theorem symbol_common_in_cone {a b σ : ℝ} (h₁ : 0<a+b) (h₂ : 0<a-b)
    (hl : min a (-b)≤σ) (hu : σ≤max (-a) (-b)) : σ=-b := by
  rw [min_eq_right (by linarith)] at hl
  rw [max_eq_right (by linarith)] at hu
  linarith

end
end FiniteRange.Games
