import FiniteRange.Games.PolicyCalendar
import FiniteRange.Games.TimedPolicy
import FiniteRange.Games.Blocks

/-! L7: use the centered remaining-horizon value as a time-dependent
continuation. Proportional-ball convergence makes its magnitude
sublinear at all reachable starts. Its Bellman relation is exact
within a block, and has only the next block's centered value as error
at a boundary. -/

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

def blockPotential (rule : Rule) (h : ℝ) (t : ℕ) (x : X) : ℝ :=
  G.total rule (policyRemaining t) x-h*(policyRemaining t)

theorem blockPotential_bound (rule : Rule) {M h : ℝ} (hM : 0≤M) (hh : |h|≤M)
    (hpay : ∀ x i j, |G.reward x i j|≤M) (t : ℕ) (x : X) :
    |G.blockPotential rule h t x|≤2*M*(t+1) := by
  unfold blockPotential
  have hb := G.total_bound rule hpay (policyRemaining t) x
  have hr : (policyRemaining t:ℝ)≤(t:ℝ)+1 := by exact_mod_cast policyRemaining_le t
  calc
    _ ≤ |G.total rule (policyRemaining t) x|+|h*(policyRemaining t:ℕ)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (policyRemaining t))]
      nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) (policyRemaining t)),
        mul_le_mul_of_nonneg_left hr hM]

theorem blockPotential_sublinear (rule : Rule) {M h D : ℝ} (hM : 0≤M) (hh : |h|≤M)
    (hD : 0≤D) (hpay : ∀ x i j, |G.reward x i j|≤M) (origin : X)
    (hlim : ∀ A≥0, ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ x, dist x origin≤A*n →
      |G.average rule n x-h|≤ε)
    {ε : ℝ} (hε : 0<ε) :
    ∃ T : ℕ, ∀ t≥T, ∀ x, dist x origin≤D*t → |G.blockPotential rule h t x|≤ε*(t+1) := by
  let α := ε/(2*(2*M+1))
  have hα : 0<α := by dsimp [α]; positivity
  obtain ⟨N,hN⟩ := hlim (D/α) (by positivity) ε hε
  obtain ⟨T,hT⟩ := exists_nat_gt ((N:ℝ)/α)
  refine ⟨T,?_⟩
  intro t ht x hx
  let r := policyRemaining t
  have hr : 0<r := policyRemaining_pos t
  have hrR : 0<(r:ℝ) := by exact_mod_cast hr
  have hr' : (r:ℝ)≤(t:ℝ)+1 := by exact_mod_cast policyRemaining_le t
  change |G.total rule r x-h*r|≤ε*(t+1)
  by_cases hsmall : (r:ℝ)≤α*(t+1)
  · have hb := G.total_bound rule hpay r x
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hrR.le]
    have hα' : 2*M*α≤ε := by
      dsimp [α]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0<2*(2*M+1))).mpr
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hh hrR.le,
      mul_le_mul_of_nonneg_left hsmall (show 0≤2*M by positivity),
      mul_le_mul_of_nonneg_right hα' (show 0≤(t:ℝ)+1 by positivity)]
  · have hlarge : α*(t+1)<r := lt_of_not_ge hsmall
    have hNr : N≤r := by
      have ht' : (N:ℝ)/α<(t:ℝ) := hT.trans_le (by exact_mod_cast ht)
      have hh := (div_lt_iff₀ hα).mp ht'
      exact_mod_cast (show (N:ℝ)≤r by nlinarith)
    have hdist : dist x origin≤D/α*r := by
      have hh := (lt_div_iff₀ hα).mpr (by nlinarith : (t:ℝ)*α<r)
      have he := mul_le_mul_of_nonneg_left hh.le hD
      exact hx.trans (he.trans_eq (by ring))
    have hbound := hN r hNr x hdist
    unfold Game.average at hbound
    rw [show G.total rule r x/(r:ℝ)-h=(G.total rule r x-h*r)/(r:ℝ) by field_simp,abs_div,abs_of_pos hrR] at hbound
    exact ((div_le_iff₀ hrR).mp hbound).trans (mul_le_mul_of_nonneg_left hr' hε.le)

def boundaryError (M ε : ℝ) (T t : ℕ) : ℝ :=
  if policyRemaining t=1 then if T≤t+1 then ε*(t+2) else 2*M*(t+2) else 0

theorem blockPotential_step (rule : Rule) {M h D ε : ℝ} (hM : 0≤M) (hh : |h|≤M)
    (hD : ∀ x i j, dist (G.next x i j) x≤D) (hpay : ∀ x i j, |G.reward x i j|≤M)
    (origin : X) (T : ℕ)
    (hsmall : ∀ t≥T, ∀ x, dist x origin≤D*t → |G.blockPotential rule h t x|≤ε*(t+1))
    (t : ℕ) (x : X) (hx : dist x origin≤D*t) :
    h+G.blockPotential rule h t x-boundaryError M ε T t≤G.T rule (G.blockPotential rule h (t+1)) x ∧
      G.T rule (G.blockPotential rule h (t+1)) x≤h+G.blockPotential rule h t x+boundaryError M ε T t := by
  by_cases hboundary : policyRemaining t=1
  · have hnext (i : I) (j : J) : dist (G.next x i j) origin≤D*((t+1:ℕ):ℝ) := by
      push_cast
      linarith [dist_triangle (G.next x i j) x origin,hD x i j]
    have herror (i : I) (j : J) : |G.blockPotential rule h (t+1) (G.next x i j)|≤boundaryError M ε T t := by
      unfold boundaryError
      rw [if_pos hboundary]
      split
      · rename_i ht
        have h := hsmall (t+1) ht (G.next x i j) (hnext i j)
        push_cast at h
        exact h.trans_eq (by ring)
      · have h := G.blockPotential_bound rule hM hh hpay (t+1) (G.next x i j)
        push_cast at h
        exact h.trans_eq (by ring)
    have hT : |G.T rule (G.blockPotential rule h (t+1)) x-G.total rule 1 x|≤boundaryError M ε T t := by
      unfold Game.T Game.bellman Game.total
      simp only [Game.evaluation_succ,Game.evaluation_zero,one_mul,mul_zero,add_zero]
      apply matrixValue_abs_sub_le
      intro i j
      simpa only [one_mul,Game.evaluation_zero,add_zero,add_sub_cancel_left] using herror i j
    unfold blockPotential at *
    rw [hboundary,Nat.cast_one,mul_one]
    exact ⟨by linarith [(abs_le.mp hT).1],by linarith [(abs_le.mp hT).2]⟩
  · have hr := policyRemaining_pos t
    have hr' : (policyRemaining t:ℝ)=(policyRemaining t-1:ℕ)+1 := by
      exact_mod_cast (show policyRemaining t=(policyRemaining t-1)+1 by omega)
    have he : G.blockPotential rule h (t+1)=fun y => G.total rule (policyRemaining t-1) y+(-h*(policyRemaining t-1:ℕ)) := by
      funext y
      unfold blockPotential
      rw [policyRemaining_succ_of_ne t hboundary]
      ring
    have hstep : G.T rule (G.blockPotential rule h (t+1)) x=h+G.blockPotential rule h t x := by
      rw [he]
      have hh := G.bellman_add_const rule 1 1 (-h*(policyRemaining t-1:ℕ)) (G.total rule (policyRemaining t-1)) x
      simp only [one_mul] at hh
      change G.T rule (fun y => G.total rule (policyRemaining t-1) y+(-h*(policyRemaining t-1:ℕ))) x=
        G.T rule (G.total rule (policyRemaining t-1)) x+(-h*(policyRemaining t-1:ℕ)) at hh
      rw [hh]
      have htotal : G.T rule (G.total rule (policyRemaining t-1)) x=G.total rule (policyRemaining t) x := by
        nth_rw 2 [show policyRemaining t=(policyRemaining t-1)+1 by omega]
        rfl
      rw [htotal]
      unfold blockPotential
      rw [hr']
      ring
    rw [hstep]
    simp [boundaryError,hboundary]

end Game
end
end FiniteRange.Games
