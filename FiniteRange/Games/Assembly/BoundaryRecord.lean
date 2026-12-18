import FiniteRange.Games.RecordContact

/-! H9. The two record maxima in the escape alternative. The first
maximum supplies high values at every smaller age, and the successful
annulus brings the second maximum close to the first center. -/
open Set Metric Filter
namespace FiniteRange.Games
noncomputable section
namespace Game
variable {X I J : Type*} [PseudoMetricSpace X]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem record_max_total (G : Game X I J) (rule : Rule) {D : ℝ}
    (hmove : ∀ x i j, dist (G.next x i j) x ≤ D) (c : ℝ) (N : ℕ) (x₀ y : X)
    (hmax : ∀ x, G.recordHeight rule D c N x₀ x ≤ G.recordHeight rule D c N x₀ y)
    {t : ℕ} (ht : 0<t) (hage : t≤G.recordAge rule D c N x₀ y) :
    c*t ≤ G.total rule t y := by
  let F := G.recordHeight rule D c N x₀
  have hlo := G.recordHeight_evolve rule hmove c N x₀ y ht hage
  have hhi := G.iterate_local_le rule 1 1 zero_le_one hmove
    (f := F) (g := fun _ => 0+F y) t y (fun z _ => by simpa using hmax z)
  change F y+c*t ≤ (G.bellman rule 1 1)^[t] F y at hlo
  rw [G.iterate_add_const,one_pow,one_mul] at hhi
  have he := G.evaluation_iterate rule 1 1 t
  change G.total rule t = (G.bellman rule 1 1)^[t] (fun _ => 0) at he
  rw [← he] at hhi
  linarith only [hlo,hhi]

theorem high_record_center (G : Game X I J) (rule : Rule) {D : ℝ}
    (hD : 0<D) (hmove : ∀ x i j, dist (G.next x i j) x ≤ D)
    {M c H : ℝ} (hM : 0≤M) (hpay : ∀ x i j, |G.reward x i j|≤M)
    (N : ℕ) (x₀ : X) (ball : Finset X) (hball : ∀ x, x∈ball ↔ dist x x₀≤D*N)
    (hhigh : H<G.total rule N x₀-c*N) :
    ∃ y, dist y x₀≤D*N ∧ H<G.recordHeight rule D c N x₀ y ∧
      (∀ x, G.recordHeight rule D c N x₀ x ≤ G.recordHeight rule D c N x₀ y) ∧
      ∀ t : ℕ, 0<t → (M+|c|)*t≤H → c*t≤G.total rule t y := by
  obtain ⟨y,hy,hmax⟩ := G.recordHeight_globalMax rule hD.le c N x₀ ball hball
  have hh := (hhigh.trans_le (G.le_recordHeight rule D c N x₀ x₀ N (by simp [recordAges]))).trans_le (hmax x₀)
  refine ⟨y,hy,hh,hmax,fun t ht hT => ?_⟩
  exact G.record_max_total rule hmove c N x₀ y hmax ht
    (G.recordAge_ge_of_height rule D c N x₀ y hM hpay t (hT.trans_lt hh))

/-- The second record is made at an age n with D*n≤R/4. The ring
test at T=ceil(R/j) excludes its center outside the O(R/j) ball.
Here hT₁,hT₂ allow any integer T in [R/j,2R/j]. -/
theorem ring_record_center (G : Game X I J) (rule : Rule) {D : ℝ}
    (hD : 1≤D) (hmove : ∀ x i j, dist (G.next x i j) x ≤ D)
    {M b c H α u R : ℝ} (hM : 0≤M) (hpay : ∀ x i j, |G.reward x i j|≤M)
    (hbc : b<c) (hu : 1≤u) (_hα : 0<α)
    (n T : ℕ) (y : X) (ball : Finset X) (hball : ∀ x, x∈ball ↔ dist x y≤D*n)
    (hn : D*n≤R/4) (hT₁ : u≤(T:ℝ)) (hT₂ : (T:ℝ)≤2*u)
    (hT : (M+|c|)*T≤H) (hbudget : α*R+(M+|c|)*(α*R)≤H)
    (hhigh : H<G.total rule n y-c*n)
    (hring : ∀ x, u≤dist x y → dist x y≤R → D*T≤dist x y/8 →
      G.total rule T x≤b*T) :
    ∃ z, dist z y<16*D*u ∧ dist z y≤D*n ∧
      H<G.recordHeight rule D c n y z ∧
      (∀ x, G.recordHeight rule D c n y x ≤ G.recordHeight rule D c n y z) ∧
      ∃ W : X→ℝ, W z=0 ∧ (∀ x, 0≤W x) ∧
        (∀ x, W x=G.recordHeight rule D c n y z-G.recordHeight rule D c n y x) ∧
        ∀ x (t : ℕ), 0<t → (t:ℝ)≤α*R → W x≤α*R →
          t≤G.recordAge rule D c n y x := by
  obtain ⟨z,hz,hheight,hmax,hall⟩ :=
    G.high_record_center rule (zero_lt_one.trans_le hD) hmove hM hpay n y ball hball hhigh
  have hR : 0≤R := by linarith only [hn,mul_nonneg (zero_le_one.trans hD) (Nat.cast_nonneg (α := ℝ) n)]
  have ht : 0<T := by exact_mod_cast (show 0<(T:ℝ) by linarith only [hu,hT₁])
  have hz' : dist z y<16*D*u := by
    by_contra! hfar
    have hfar' : u≤dist z y := by
      have hh := mul_le_mul_of_nonneg_right hD (show 0≤u by linarith only [hu])
      linarith only [hfar,hh,hu]
    have hfit : D*T≤dist z y/8 := by
      have hh := mul_le_mul_of_nonneg_left hT₂ (zero_le_one.trans hD)
      linarith only [hh,hfar]
    have hupper := hring z hfar' (hz.trans (by linarith only [hn,hR])) hfit
    have hlower := hall T ht hT
    have hgap := mul_pos (sub_pos.mpr hbc) (show 0<(T:ℝ) by exact_mod_cast ht)
    linarith only [hupper,hlower,hgap]
  refine ⟨z,hz',hz,hheight,hmax,fun x => G.recordHeight rule D c n y z-G.recordHeight rule D c n y x,
    sub_self _,fun x => sub_nonneg.mpr (hmax x),fun _ => rfl,?_⟩
  intro x t _ ht hW
  apply G.recordAge_ge_of_height rule D c n y x hM hpay t
  have hb := mul_le_mul_of_nonneg_left ht (add_nonneg hM (abs_nonneg c))
  linarith only [hbudget,hheight,hW,hb]

end Game
end
end FiniteRange.Games
