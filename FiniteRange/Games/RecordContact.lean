import FiniteRange.Games.Record

/-! H6: select the actual global record maximum on a finite reachable
ball. A sufficiently high horizon at any start forces a contact at the
smaller scale. -/

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [PseudoMetricSpace X]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem recordHeight_globalMax (G : Game X I J) (rule : Rule) {D : ℝ}
    (hD : 0 ≤ D) (c : ℝ) (N : ℕ) (x₀ : X) (ball : Finset X)
    (hball : ∀ x, x ∈ ball ↔ dist x x₀ ≤ D*N) :
    ∃ y, dist y x₀ ≤ D*N ∧
      ∀ x, G.recordHeight rule D c N x₀ x ≤ G.recordHeight rule D c N x₀ y := by
  have hmem : x₀ ∈ ball := (hball x₀).mpr (by simp; positivity)
  obtain ⟨y,hy,hmax⟩ := Finset.exists_max_image ball (G.recordHeight rule D c N x₀) ⟨x₀,hmem⟩
  refine ⟨y,(hball y).mp hy,?_⟩
  intro x
  by_cases hx : x ∈ ball
  · exact hmax x hx
  · rw [G.recordHeight_zero_outside rule hD c N x₀ x (lt_of_not_ge (fun h => hx ((hball x).mpr h)))]
    exact G.recordHeight_nonneg rule D c N x₀ y

theorem high_horizon_contact (G : Game X I J) (rule : Rule) (p q : X → ℝ)
    {D : ℝ} (hD : ∀ x i j, dist (G.next x i j) x ≤ D) (hD₀ : 0 < D)
    (c : ℝ) (N : ℕ) (x₀ : X) (k : ℕ) (v : ℝ)
    (hlinear : ∀ x y, q x-p x-(q y-p y) ≤ v*dist x y)
    {M η : ℝ} (hM : 0 ≤ M) (hpay : ∀ x i j, |(G.tilt p).reward x i j| ≤ M)
    (hhigh : (c+η)*(N:ℝ) < (G.tilt p).total rule N x₀)
    (hscale : D*k+(M+|c|)*k ≤ η*N)
    (ball : Finset X) (hball : ∀ x, x ∈ ball ↔ dist x x₀ ≤ D*N) :
    ∃ y, dist y x₀ ≤ D*N ∧ ∃ W : X → ℝ, (∀ x, 0 ≤ W x) ∧
      G.IsContact rule D p q v c (D*k) y W := by
  obtain ⟨y,hy,hmax⟩ := (G.tilt p).recordHeight_globalMax rule hD₀.le c N x₀ ball hball
  have hAge : N ∈ recordAges D N x₀ x₀ := by simp [recordAges]
  have hhigh' := (G.tilt p).le_recordHeight rule D c N x₀ x₀ N hAge
  have hheight : D*k+(M+|c|)*k < (G.tilt p).recordHeight rule D c N x₀ y := by
    linarith [hmax x₀]
  exact ⟨y,hy,fun x => (G.tilt p).recordHeight rule D c N x₀ y -
    (G.tilt p).recordHeight rule D c N x₀ x,fun x => sub_nonneg.mpr (hmax x),
    G.record_isContact rule p q hD hD₀ c N x₀ y k v (fun x => hlinear x y)
      hM hpay hmax hheight⟩

/-- Discrete contact plane test used in the hull argument H7. Under a
short-time upper bound of the tilted total, a contact comparison forces a
point of strictly smaller height relative to that slope. -/
theorem contact_plane_descent (G : Game X I J) (rule : Rule) {D : ℝ}
    (hD₀ : 0 ≤ D) (hD : ∀ x i j, dist (G.next x i j) x ≤ D)
    (ell f : X → ℝ) (k : ℕ) (x : X) (b c : ℝ)
    (hcontact : (G.S rule)^[k] f x ≤ f x-c*k)
    (hlow : (G.tilt ell).total rule k x ≤ (b+c)/2*k)
    (ball : Finset X) (hball : ∀ y, y ∈ ball ↔ dist y x ≤ D*k) :
    ∃ y, dist y x ≤ D*k ∧
      f y-ell y ≤ f x-ell x-(c-b)/2*k := by
  have hx : x ∈ ball := (hball x).mpr (by simp; positivity)
  obtain ⟨y,hy,hmin⟩ := Finset.exists_min_image ball (fun z => f z-ell z) ⟨x,hx⟩
  refine ⟨y,(hball y).mp hy,?_⟩
  have hcmp := G.S_iterate_local_le rule hD
    (f := fun z => ell z + (f y-ell y)) (g := f) k x
    (fun z hz => by linarith [hmin z ((hball z).mpr hz)])
  rw [G.S_iterate_add_const,G.dual_iterate_affine rule ell k x] at hcmp
  linarith

end Game
end
end FiniteRange.Games
