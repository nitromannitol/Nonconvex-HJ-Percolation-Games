import FiniteRange.Games.RecordContact

/-! L8, Step 1. The cone record of the horizon totals inherits the
one-sided spatial bound. Shortening the maximizing age by the integer
distance (D≥1) avoids a real-floor approximation. The recentered record
is an actual one-turn contact. -/
namespace FiniteRange.Games
noncomputable section
namespace Game
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- The ordered record estimate, using only the deterministic age bound
and the assumed one-sided comparison of horizon totals. -/
theorem record_ordered_height (G : Game ℤ I J) (rule : Rule)
    (hdist : ∀ x z : ℤ, dist x z=|((z-x:ℤ):ℝ)|)
    {D M C : ℝ} (hD : 1≤D) (hM : 0≤M) (hC : 0≤C)
    (hpay : ∀ x i j, |G.reward x i j|≤M) (c : ℝ) (N : ℕ) (x₀ x z : ℤ)
    {k : ℤ} (hk : 1≤k) (hxz : k≤z-x)
    (horder : ∀ n : ℕ, 0<n → ∀ x z : ℤ, k≤z-x →
      G.total rule n x-G.total rule n z≤C*((z-x:ℤ):ℝ)) :
    G.recordHeight rule D c N x₀ x-G.recordHeight rule D c N x₀ z ≤
      (C+M+|c|)*((z-x:ℤ):ℝ) := by
  let l := G.recordAge rule D c N x₀ x
  let m := (z-x).toNat
  have hm : (m:ℤ)=z-x := by dsimp [m]; omega
  have hm' : (m:ℝ)=((z-x:ℤ):ℝ) := by exact_mod_cast hm
  have hdx : dist z x=(m:ℝ) := by
    rw [dist_comm,hdist,abs_of_nonneg (by exact_mod_cast (show 0≤z-x by omega)),hm']
  have hm0 : 0≤((z-x:ℤ):ℝ) := by exact_mod_cast (show 0≤z-x by omega)
  have hnonneg := G.recordHeight_nonneg rule D c N x₀ z
  change G.total rule l x-c*l-G.recordHeight rule D c N x₀ z≤_
  by_cases hml : m≤l
  · have hl : 0<l := by omega
    have hfit : dist x x₀+D*(l:ℝ)≤D*N := by
      have hmem := G.recordAge_mem rule D c N x₀ x
      simp only [recordAges,Finset.mem_filter] at hmem
      rcases hmem.2 with h | h
      · exact (hl.ne' h).elim
      · exact h
    have hshort : l-m ∈ recordAges D N x₀ z := by
      simp only [recordAges,Finset.mem_filter,Finset.mem_range]
      refine ⟨by have := G.recordAge_le rule D c N x₀ x; omega,Or.inr ?_⟩
      rw [Nat.cast_sub hml]
      have hh := dist_triangle z x x₀
      rw [hdx] at hh
      nlinarith [mul_le_mul_of_nonneg_right hD (show (0:ℝ)≤m by positivity)]
    have hrec := G.le_recordHeight rule D c N x₀ z (l-m) hshort
    have hage := G.total_age_bound rule hpay (l-m) m z
    rw [Nat.sub_add_cancel hml] at hage
    have hord := horder l hl x z hxz
    have hcc := mul_le_mul_of_nonneg_left (neg_le_abs c) (show 0≤(m:ℝ) by positivity)
    rw [Nat.cast_sub hml] at hrec
    rw [← hm']
    nlinarith [(abs_le.mp hage).2]
  · have hlm : (l:ℝ)≤m := by exact_mod_cast (le_of_not_ge hml)
    have hh := G.total_bound rule hpay l x
    have hc := mul_le_mul_of_nonneg_left hlm (show 0≤M+|c| by positivity)
    have hcc := mul_le_mul_of_nonneg_right (neg_le_abs c) (show (0:ℝ)≤l by positivity)
    rw [← hm']
    nlinarith [(abs_le.mp hh).2,mul_nonneg hC (show (0:ℝ)≤m by positivity)]

/-- The one-turn record contact, with the ordered height bound inherited
from all horizon totals at the tested tilt. G already includes that tilt. -/
theorem line_record_contact (G : Game ℤ I J) (rule : Rule)
    (hdist : ∀ x z : ℤ, dist x z=|((z-x:ℤ):ℝ)|)
    {D M C R η : ℝ} (hD : 1≤D) (hM : 0≤M) (hC : 0≤C) (_hR : 0≤R)
    (hmove : ∀ x i j, dist (G.next x i j) x≤D)
    (hpay : ∀ x i j, |G.reward x i j|≤M) (c : ℝ) (N : ℕ) (x₀ : ℤ)
    (hhigh : (c+η)*(N:ℝ)<G.total rule N x₀) (hsize : R+(M+|c|)≤η*N)
    {k : ℤ} (hk : 1≤k)
    (horder : ∀ n : ℕ, 0<n → ∀ x z : ℤ, k≤z-x →
      G.total rule n x-G.total rule n z≤C*((z-x:ℤ):ℝ))
    (ball : Finset ℤ) (hball : ∀ x, x∈ball ↔ dist x x₀≤D*N) :
    ∃ y W, dist y x₀≤D*N ∧ W y=0 ∧ (∀ x, 0≤W x) ∧
      (∀ x z : ℤ, k≤z-x → W z-W x≤(C+M+|c|)*((z-x:ℤ):ℝ)) ∧
      ∀ x, W x<R → G.S rule W x≤W x-c := by
  obtain ⟨y,hy,hmax⟩ := G.recordHeight_globalMax rule (by linarith) c N x₀ ball hball
  let F := G.recordHeight rule D c N x₀
  let W := fun x => F y-F x
  have hrec := G.le_recordHeight rule D c N x₀ x₀ N (by simp [recordAges])
  have hFy : η*N<F y := by dsimp [F]; linarith [hmax x₀]
  refine ⟨y,W,hy,sub_self _,fun x => sub_nonneg.mpr (hmax x),?_,?_⟩
  · intro x z hxz
    dsimp [W]
    linarith [G.record_ordered_height rule hdist hD hM hC hpay c N x₀ x z hk hxz horder]
  intro x hx
  have hage : 1≤G.recordAge rule D c N x₀ x := by
    apply G.recordAge_ge_of_height rule D c N x₀ x hM hpay 1
    change F y-F x<R at hx
    push_cast
    linarith
  have hs := G.recordHeight_evolve rule hmove c N x₀ x (by norm_num : 0<1) hage
  rw [Function.iterate_one,Nat.cast_one,mul_one] at hs
  change F x+c≤G.T rule F x at hs
  have he : G.S rule W x=F y-G.T rule F x := by
    unfold S W
    rw [show (fun z => -(F y-F z)) = (fun z => F z+(-F y)) by funext z; ring,
      Game.T,Game.bellman_add_const,one_mul]
    ring
  rw [he]
  dsimp [W]
  linarith

end Game
end
end FiniteRange.Games
