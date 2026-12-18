import FiniteRange.Games.Contact

/-! ## H6: the finite space-time maximum and the contact it produces -/

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [PseudoMetricSpace X]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

omit [PseudoMetricSpace X] in
/-- Conjugacy for arbitrary perturbations of the plane. -/
theorem dual_iterate_tilt (rule : Rule) (ell f : X → ℝ) (n : ℕ) (x : X) :
    (G.S rule)^[n] (fun y => ell y + f y) x =
      ell x - ((G.tilt ell).T rule)^[n] (fun y => -f y) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', funext ih]
    simpa only [sub_eq_add_neg, neg_neg] using
      G.dual_tilt rule ell (fun y => -((G.tilt ell).T rule)^[n] (fun z => -f z) y) x

/-- Ages in the space-time cone. Age zero is always admissible. -/
def recordAges (D : ℝ) (N : ℕ) (x₀ x : X) : Finset ℕ :=
  Finset.filter (fun l => l = 0 ∨ dist x x₀ + D*l ≤ D*N) (Finset.range (N+1))

theorem recordAges_zero (D : ℝ) (N : ℕ) (x₀ x : X) :
    0 ∈ recordAges D N x₀ x := by simp [recordAges]

/-- A maximizing age for W_l - c*l over the cone above a site. -/
def recordAge (rule : Rule) (D c : ℝ) (N : ℕ) (x₀ x : X) : ℕ :=
  Classical.choose (Finset.exists_max_image (recordAges D N x₀ x)
    (fun l => G.total rule l x - c*l) ⟨0, recordAges_zero D N x₀ x⟩)

theorem recordAge_mem (rule : Rule) (D c : ℝ) (N : ℕ) (x₀ x : X) :
    G.recordAge rule D c N x₀ x ∈ recordAges D N x₀ x :=
  (Classical.choose_spec (Finset.exists_max_image (recordAges D N x₀ x)
    (fun l => G.total rule l x - c*l) ⟨0, recordAges_zero D N x₀ x⟩)).1

def recordHeight (rule : Rule) (D c : ℝ) (N : ℕ) (x₀ x : X) : ℝ :=
  G.total rule (G.recordAge rule D c N x₀ x) x - c * G.recordAge rule D c N x₀ x

theorem le_recordHeight (rule : Rule) (D c : ℝ) (N : ℕ) (x₀ x : X)
    (l : ℕ) (hl : l ∈ recordAges D N x₀ x) :
    G.total rule l x - c*l ≤ G.recordHeight rule D c N x₀ x :=
  (Classical.choose_spec (Finset.exists_max_image (recordAges D N x₀ x)
    (fun l => G.total rule l x - c*l) ⟨0, recordAges_zero D N x₀ x⟩)).2 l hl

theorem recordHeight_nonneg (rule : Rule) (D c : ℝ) (N : ℕ) (x₀ x : X) :
    0 ≤ G.recordHeight rule D c N x₀ x := by
  simpa [total] using G.le_recordHeight rule D c N x₀ x 0 (recordAges_zero D N x₀ x)

theorem recordAge_le (rule : Rule) (D c : ℝ) (N : ℕ) (x₀ x : X) :
    G.recordAge rule D c N x₀ x ≤ N := by
  have h := G.recordAge_mem rule D c N x₀ x
  simp only [recordAges, Finset.mem_filter, Finset.mem_range] at h
  omega

theorem recordHeight_zero_outside (rule : Rule) {D : ℝ} (hD : 0 ≤ D)
    (c : ℝ) (N : ℕ) (x₀ x : X) (hx : D*N < dist x x₀) :
    G.recordHeight rule D c N x₀ x = 0 := by
  have h := G.recordAge_mem rule D c N x₀ x
  simp only [recordAges, Finset.mem_filter] at h
  rcases h.2 with hz | hfit
  · simp [recordHeight, hz, total]
  · have hnonneg : 0 ≤ D * (G.recordAge rule D c N x₀ x : ℝ) :=
      mul_nonneg hD (by positivity)
    linarith

/-- Equation e:local on the T side. From maximizing age l≥t, every t-turn
successor admits the remaining age l-t. -/
theorem recordHeight_evolve (rule : Rule) {D : ℝ}
    (hD : ∀ x i j, dist (G.next x i j) x ≤ D)
    (c : ℝ) (N : ℕ) (x₀ x : X) {t : ℕ}
    (ht : 0 < t) (htl : t ≤ G.recordAge rule D c N x₀ x) :
    G.recordHeight rule D c N x₀ x + c*t ≤
      (G.T rule)^[t] (G.recordHeight rule D c N x₀) x := by
  let l := G.recordAge rule D c N x₀ x
  have hlmem := G.recordAge_mem rule D c N x₀ x
  simp only [recordAges, Finset.mem_filter, Finset.mem_range] at hlmem
  have hfit : dist x x₀ + D*l ≤ D*N := by
    rcases hlmem.2 with hzero | hfit
    · omega
    · exact hfit
  have hl : l ≤ N := G.recordAge_le rule D c N x₀ x
  have hcast : ((l-t : ℕ) : ℝ) = (l:ℝ)-t := Nat.cast_sub htl
  have hcomp : ∀ y, dist y x ≤ D*t →
      G.total rule (l-t) y - c*(l-t : ℕ) ≤ G.recordHeight rule D c N x₀ y := by
    intro y hy
    apply G.le_recordHeight
    simp only [recordAges, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, Or.inr ?_⟩
    rw [hcast]
    nlinarith [dist_triangle y x x₀]
  have hh := G.iterate_local_le rule 1 1 zero_le_one hD
    (f := fun y => G.total rule (l-t) y - c*(l-t : ℕ))
    (g := G.recordHeight rule D c N x₀) t x hcomp
  have hf : (fun y => G.total rule (l-t) y - c*(l-t : ℕ)) =
      (fun y => G.total rule (l-t) y + -(c*(l-t : ℕ))) := by
    funext y
    ring
  rw [hf, G.iterate_add_const, one_pow, one_mul] at hh
  have heval : (G.T rule)^[t] (G.total rule (l-t)) = G.total rule l := by
    change (G.bellman rule 1 1)^[t] (G.evaluation rule 1 1 (l-t)) =
      G.evaluation rule 1 1 l
    rw [← G.evaluation_add, Nat.add_sub_of_le htl]
  change (G.T rule)^[t] (G.total rule (l-t)) x + -(c*(l-t : ℕ)) ≤
    (G.T rule)^[t] (G.recordHeight rule D c N x₀) x at hh
  rw [heval, hcast] at hh
  change G.total rule l x - c*l + c*t ≤ _
  linarith

/-- A maximizing age controls the dual evolution of the recentered record. -/
theorem record_dual_comparison (rule : Rule) (ell : X → ℝ) {D : ℝ}
    (hD : ∀ x i j, dist (G.next x i j) x ≤ D)
    (c : ℝ) (N : ℕ) (x₀ y x : X) {t : ℕ}
    (ht : 0 < t) (htl : t ≤ (G.tilt ell).recordAge rule D c N x₀ x) :
    (G.S rule)^[t] (fun z => ell z + ((G.tilt ell).recordHeight rule D c N x₀ y -
      (G.tilt ell).recordHeight rule D c N x₀ z)) x ≤
      ell x + ((G.tilt ell).recordHeight rule D c N x₀ y -
        (G.tilt ell).recordHeight rule D c N x₀ x) - c*t := by
  let F := (G.tilt ell).recordHeight rule D c N x₀
  have hs := G.dual_iterate_tilt rule ell (fun z => F y-F z) t x
  rw [show (fun z => -(F y-F z)) = (fun z => F z + -F y) by funext z; ring] at hs
  change _ = ell x - ((G.tilt ell).bellman rule 1 1)^[t] (fun z => F z + -F y) x at hs
  rw [(G.tilt ell).iterate_add_const, one_pow, one_mul] at hs
  have h := (G.tilt ell).recordHeight_evolve rule hD c N x₀ x ht htl
  change F x+c*t ≤ ((G.tilt ell).bellman rule 1 1)^[t] F x at h
  change (G.S rule)^[t] (fun z => ell z + (F y-F z)) x ≤ ell x + (F y-F x) - c*t
  rw [hs]
  linarith

/-- A record height above the absolute per-turn bound times t must have
a maximizing age at least t. -/
theorem recordAge_ge_of_height (rule : Rule) (D c : ℝ) (N : ℕ) (x₀ x : X)
    {M : ℝ} (hM : 0 ≤ M) (hpay : ∀ x i j, |G.reward x i j| ≤ M)
    (t : ℕ) (hF : (M+|c|)*t < G.recordHeight rule D c N x₀ x) :
    t ≤ G.recordAge rule D c N x₀ x := by
  let l := G.recordAge rule D c N x₀ x
  by_contra! h
  have hl : (l:ℝ) ≤ t := by exact_mod_cast h.le
  have hbound := (le_abs_self _).trans (G.total_bound rule hpay l x)
  have hcl := mul_le_mul_of_nonneg_right (neg_le_abs c) (by positivity : 0 ≤ (l:ℝ))
  have htl := mul_le_mul_of_nonneg_left hl (add_nonneg hM (abs_nonneg c))
  change (M+|c|)*t < G.total rule l x - c*l at hF
  nlinarith

/-- A global maximizer of the record gives a genuine contact whenever its
height exceeds the cutoff plus the absolute bound for k turns. -/
theorem record_isContact (rule : Rule) (p q : X → ℝ) {D : ℝ}
    (hD : ∀ x i j, dist (G.next x i j) x ≤ D) (hD0 : 0 < D)
    (c : ℝ) (N : ℕ) (x₀ y : X) (k : ℕ) (v : ℝ)
    (hlinear : ∀ x, q x-p x-(q y-p y) ≤ v*dist x y)
    {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ x i j, |(G.tilt p).reward x i j| ≤ M)
    (hy : ∀ x, (G.tilt p).recordHeight rule D c N x₀ x ≤
      (G.tilt p).recordHeight rule D c N x₀ y)
    (hheight : D*k + (M+|c|)*k < (G.tilt p).recordHeight rule D c N x₀ y) :
    G.IsContact rule D p q v c (D*k) y
      (fun x => (G.tilt p).recordHeight rule D c N x₀ y -
        (G.tilt p).recordHeight rule D c N x₀ x) := by
  let F := (G.tilt p).recordHeight rule D c N x₀
  refine ⟨sub_self _, ?_, ?_⟩
  · intro z _
    exact le_trans (by linarith [hlinear z]) (sub_nonneg.mpr (hy z))
  · intro x h hh hfit hW
    have hhk : (h:ℝ) ≤ k := by
      have hdist : 0 ≤ dist x y := dist_nonneg
      nlinarith
    have hhk' : h ≤ k := by exact_mod_cast hhk
    have hage : k ≤ (G.tilt p).recordAge rule D c N x₀ x := by
      apply (G.tilt p).recordAge_ge_of_height rule D c N x₀ x hM hpay k
      change _ < F x
      change F y - F x < D*k at hW
      change D*k + (M+|c|)*k < F y at hheight
      linarith
    exact G.record_dual_comparison rule p hD c N x₀ y x hh (hhk'.trans hage)

end Game
end
end FiniteRange.Games
