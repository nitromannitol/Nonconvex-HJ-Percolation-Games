import FiniteRange.Games.Blocks

/-! H10: interpolate proportional-ball horizons between an increasing
sequence of ages whose successive ratios tend to one. -/

open Filter Topology

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [PseudoMetricSpace X]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- An unbounded increasing sequence brackets every sufficiently large age. -/
theorem age_bracket (seq : ℕ → ℕ) (hmono : Monotone seq) (hunbounded : Tendsto seq atTop atTop)
    (J₀ n : ℕ) (hn : seq J₀ ≤ n) :
    ∃ j ≥ J₀, seq j ≤ n ∧ n < seq (j+1) := by
  have hex : ∃ j, n < seq j := ((tendsto_atTop.mp hunbounded (n+1)).mono
    (fun j hj => Nat.lt_of_succ_le hj)).exists
  let k := Nat.find hex
  have hk : n < seq k := Nat.find_spec hex
  have hkJ : J₀ < k := by
    by_contra! h
    exact (not_lt_of_ge ((hmono h).trans hn)) hk
  have hkpos : 0 < k := (Nat.zero_le _).trans_lt hkJ
  let j := k-1
  have hjk : j+1 = k := by omega
  refine ⟨j, by omega, ?_, by rwa [hjk]⟩
  by_contra! h
  have hfind := Nat.find_min' hex h
  omega

/-- The same interpolation works uniformly over any index family of
games, provided all per-turn absolute bounds are at most M. -/
theorem interpolate_proportional_horizons {P : Type*} (G : P → Game X I J)
    (rule : Rule) {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ p x i j, |(G p).reward x i j| ≤ M)
    (seq : ℕ → ℕ) (hpos : ∀ j, 0 < seq j)
    (hmono : Monotone seq) (hunbounded : Tendsto seq atTop atTop)
    (hgap : ∀ δ > 0, ∀ᶠ j in atTop, (seq (j+1):ℝ) ≤ (1+δ)*seq j)
    (origin : X) (h : P → ℝ)
    (hseq : ∀ A ≥ 0, ∀ ε > 0, ∀ᶠ j in atTop,
      ∀ p x, dist x origin ≤ A*seq j → |(G p).average rule (seq j) x-h p| ≤ ε)
    (A : ℝ) (hA : 0 ≤ A) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p x, dist x origin ≤ A*n → |(G p).average rule n x-h p| ≤ ε := by
  let δ := min 1 (ε/(4*(M+1)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδ₂ : δ ≤ ε/(4*(M+1)) := min_le_right _ _
  have hδerror : 2*M*δ ≤ ε/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4*(M+1))).mp hδ₂
    nlinarith
  obtain ⟨J₀,hJ⟩ := eventually_atTop.mp ((hgap δ hδ).and
    (hseq (2*A) (by positivity) (ε/2) (by linarith)))
  apply eventually_atTop.mpr
  refine ⟨seq J₀, ?_⟩
  intro n hn p x hx
  obtain ⟨j,hj,hjn,hjn'⟩ := age_bracket seq hmono hunbounded J₀ n hn
  have hjratio := (hJ j hj).1
  have hratio : (n:ℝ) ≤ (1+δ)*(seq j:ℝ) :=
    (by exact_mod_cast hjn'.le : (n:ℝ) ≤ seq (j+1)).trans hjratio
  have hjcast : (seq j:ℝ) ≤ n := by exact_mod_cast hjn
  have hnjpos : (0:ℝ) < seq j := by exact_mod_cast hpos j
  have hnpos : (0:ℝ) < n := hnjpos.trans_le hjcast
  have hbox : dist x origin ≤ (2*A)*(seq j:ℝ) := by
    have hn' : (n:ℝ) ≤ 2*seq j := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hn' hA]
  have hs := (hJ j hj).2 p x hbox
  have ha := (G p).average_age_bound rule (hpay p) (hpos j) (n-seq j) x
  rw [Nat.add_sub_of_le hjn, Nat.cast_sub hjn] at ha
  have ha' : |(G p).average rule n x-(G p).average rule (seq j) x| ≤ 2*M*δ := by
    apply ha.trans
    apply (div_le_iff₀ (by linarith : 0 < (seq j:ℝ)+((n:ℝ)-seq j))).mpr
    have hdiff : (n:ℝ)-seq j ≤ δ*n := by
      nlinarith [mul_le_mul_of_nonneg_left hjcast hδ.le]
    nlinarith [mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 2*M)]
  calc
    _ = |((G p).average rule n x-(G p).average rule (seq j) x) +
      ((G p).average rule (seq j) x-h p)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add ha' hs) |>.trans (by linarith)

end Game
end
end FiniteRange.Games
