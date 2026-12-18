import FiniteRange.Games.VisitReflection
import FiniteRange.Games.PairSymbol
import FiniteRange.Games.MoveLattice

/-! S5: at a zero of the pure symbol a positively projected generating
direction cannot be supplied by a forceable visit. The remaining
one-turn pair bound has orthogonal common displacement and strict cone
loss. -/

open scoped RealInnerProductSpace

namespace FiniteRange.Games

noncomputable section

variable {X I J K : Type*} [AddCommGroup X] [DecidableEq X]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype K]

/-- If nonnegative integer combinations generate both signs of each
nonzero projected displacement, some generator has positive projection. -/
theorem positive_generating_direction (e : K → X) (p : X →+ ℝ) (w : X) (hw : p w≠0)
    (hgen : ∀ t : X, t=w ∨ t= -w → ∃ n : K → ℕ, t=∑ k, n k • e k) :
    ∃ k, 0<p (e k) := by
  classical
  by_contra! h
  have hn (t : X) (ht : t=w ∨ t= -w) : p t≤0 := by
    obtain ⟨n,rfl⟩ := hgen t ht
    rw [map_sum]
    simp only [map_nsmul,nsmul_eq_mul]
    exact Finset.sum_nonpos (fun k _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (h k))
  have h₁ := hn w (Or.inl rfl)
  have h₂ := hn (-w) (Or.inr rfl)
  rw [map_neg] at h₂
  exact hw (by linarith)

/-- On a direction e with positive slope projection, a zero pure symbol
excludes both allowed visit alternatives in S2. Consequently if the
third directional alternative holds, its shared jump is orthogonal. -/
theorem zero_symbol_direction_pair (q : I → J → X) (g : X → I → J → ℝ)
    (rule : Rule) (e v : X) (A : X → ℝ) {M B : ℝ} (hM : 0≤M) (hB : 0≤B)
    (hg : ∀ x i j, |g x i j|≤M) (hA : ∀ x, |A x|≤M)
    (p : X →+ ℝ) (hjump : ∀ i j, |p (q i j)|≤B) (he : 0<p e)
    (hzero : pureSymbol q rule p=0)
    (hdir : (∃ C, (latticeGame q g).ForcesMinVisit rule 0 e C) ∨
      (∃ C, (latticeGame q g).ForcesMaxVisit rule 0 (-e) C) ∨
      (latticeGame q g).PairBounds rule e v A M) :
    (latticeGame q g).PairBounds rule e v A M ∧ p v=0 := by
  have hneg : (-p) e<(-p) 0 := by simpa using neg_lt_zero.mpr he
  have hpos : (-p) 0<(-p) (-e) := by simpa using he
  have htilt : matrixValue rule (fun i j => (-p) (q i j))=0 := hzero
  rcases hdir with ⟨C,hmin⟩|⟨C,hmax⟩|hpair
  · have h := min_visit_symbol_negative q g (-p) rule hB (fun i j => by simpa using hjump i j) 0 e hneg hmin
    rw [htilt] at h
    linarith
  · have h := max_visit_symbol_positive q g (-p) rule hB (fun i j => by simpa using hjump i j) 0 (-e) hpos hmax
    rw [htilt] at h
    linarith
  · have hp := pure_symbol_pair_bounds q g rule e v A hM hg hA hpair p
    exact ⟨hpair,zero_symbol_common_jump he hzero hp.1 hp.2⟩

end
end FiniteRange.Games
