import FiniteRange.Games.Assembly.BoundaryRecord

/-! H9 equation e:mod for the escape record. Compare at the genuine
maximizing age, then remove the ceiling of the distance divided by D
(or the whole age) so the comparison fits the space-time cone. -/
namespace FiniteRange.Games
noncomputable section
namespace Game
variable {X I J : Type*} [PseudoMetricSpace X]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem recordHeight_ordered_modulus (G : Game X I J) (rule : Rule) {D : ℝ} (hD : 0<D)
    {M c e C : ℝ} (hM : 0≤M) (hpay : ∀ x i j, |G.reward x i j|≤M)
    (N : ℕ) (x₀ y x : X)
    (hcompare : let l := G.recordAge rule D c N x₀ y
      G.total rule l y-G.total rule l x≤e+C*dist x y) :
    G.recordHeight rule D c N x₀ y-G.recordHeight rule D c N x₀ x≤
      e+C*dist x y+(M+|c|)*(dist x y/D+1) := by
  let l := G.recordAge rule D c N x₀ y
  let k := min l ⌈dist x y/D⌉₊
  let r := l-k
  have hk : k≤l := min_le_left _ _
  have hkl : (k:ℝ)≤dist x y/D+1 :=
    (show (k:ℝ)≤(⌈dist x y/D⌉₊:ℕ) by exact_mod_cast min_le_right l ⌈dist x y/D⌉₊).trans
      (Nat.ceil_lt_add_one (div_nonneg dist_nonneg hD.le)).le
  have hsum : r+k=l := Nat.sub_add_cancel hk
  have hl := G.recordAge_le rule D c N x₀ y
  have hlmem := G.recordAge_mem rule D c N x₀ y
  change l∈recordAges D N x₀ y at hlmem
  have hrmem : r∈recordAges D N x₀ x := by
    by_cases hr : r=0
    · rw [hr]; exact recordAges_zero D N x₀ x
    have hkc : k=⌈dist x y/D⌉₊ := by
      apply min_eq_right
      by_contra! h
      have hh : k=l := min_eq_left h.le
      exact hr (by simp [r,hh])
    have hl0 : l≠0 := by omega
    simp only [recordAges,Finset.mem_filter,Finset.mem_range] at hlmem ⊢
    refine ⟨by omega,Or.inr ?_⟩
    have hfit := hlmem.2.resolve_left hl0
    have hcut : dist x y≤D*(k:ℝ) := by
      have hh := (div_le_iff₀ hD).mp (Nat.le_ceil (dist x y/D))
      rw [hkc,mul_comm]
      exact hh
    have hcast : (r:ℝ)=(l:ℝ)-k := Nat.cast_sub hk
    rw [hcast]
    nlinarith only [hfit,hcut,dist_triangle x y x₀]
  have hrecord := G.le_recordHeight rule D c N x₀ x r hrmem
  have hage := (abs_le.mp (G.total_age_bound rule hpay r k x)).2
  rw [hsum] at hage
  have hcl : -c*(k:ℝ)≤|c| * k :=
    mul_le_mul_of_nonneg_right (neg_le_abs c) (Nat.cast_nonneg _)
  have herror := mul_le_mul_of_nonneg_left hkl (add_nonneg hM (abs_nonneg c))
  have hcast : (r:ℝ)=(l:ℝ)-k := Nat.cast_sub hk
  change G.total rule l y-G.total rule l x≤e+C*dist x y at hcompare
  change G.total rule l y-c*l-G.recordHeight rule D c N x₀ x≤_
  rw [hcast] at hrecord
  nlinarith only [hcompare,hage,hrecord,herror,hcl]

end Game
end
end FiniteRange.Games
