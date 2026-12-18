import FiniteRange.Games.VisitReflection
import FiniteRange.Games.Tilt

/-! S2 and H1: actual spatial comparison in the exact-visit case.
The visit strategy only uses the dynamics, so the same bound holds
for every realized reward field and every tilt. -/

namespace FiniteRange.Games

noncomputable section

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}

/-- The same player supplies all visits on each lattice translate. -/
theorem visit_spatial_comparison (q : I → J → Site d) (rule : Rule) {C : ℝ} (hC : 0≤C)
    (hvisit : (∀ x y : Site d, y-x∈moveGroup q →
      (latticeGame q (fun _ _ _ => 0)).ForcesMinVisit rule x y (C*dist (embed x) (embed y))) ∨
      (∀ x y : Site d, y-x∈moveGroup q →
      (latticeGame q (fun _ _ _ => 0)).ForcesMaxVisit rule x y (C*dist (embed x) (embed y))))
    (g : PayoffField (Site d) I J) {M D S : ℝ} (hM : 0≤M) (hD : 0≤D) (hS : 0≤S)
    (hb : ∀ x i j, |g x i j|≤M) (hm : ∀ i j, ‖embed (q i j)‖≤D)
    (p : Space d) (hp : ‖p‖≤S) (n : ℕ) (x y : Site d) (hxy : y-x∈moveGroup q) :
    |(sampleGame q (fun _ : Unit => g) () p).total rule n x-
      (sampleGame q (fun _ : Unit => g) () p).total rule n y|≤2*(M+D*S)*C*dist (embed x) (embed y) := by
  let G := sampleGame q (fun _ : Unit => g) () p
  have hB : 0≤M+D*S := add_nonneg hM (mul_nonneg hD hS)
  have hpay : ∀ x i j, |G.reward x i j|≤M+D*S := fun x i j =>
    (sampleGame_bound q (fun _ : Unit => g) () p hb hm x i j).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hp hD) M)
  have hcompare (x y : Site d) (hxy : y-x∈moveGroup q) :
      G.total rule n x-G.total rule n y≤2*(M+D*S)*C*dist (embed x) (embed y) := by
    rcases hvisit with hmin|hmax
    · have hv : G.ForcesMinVisit rule x y (C*dist (embed x) (embed y)) := hmin x y hxy
      exact (G.total_steer_min_of_visit rule hB hpay x y _ (Game.ForcesMinVisit.visitBound G rule x y _ hv) n).trans_eq (by ring)
    · have hyx : x-y∈moveGroup q := by rw [← neg_sub]; exact (moveGroup q).neg_mem hxy
      have hv : G.ForcesMaxVisit rule y x (C*dist (embed y) (embed x)) := hmax y x hyx
      have hv' := Game.ForcesMaxVisit.reflect G rule y x (C*dist (embed y) (embed x)) hv
      have hh := G.total_steer_max_of_visit rule hB hpay y x _ (Game.ForcesMinVisit.visitBound G.reflect rule.reflect y x _ hv') n
      rw [dist_comm (embed y) (embed x)] at hh
      exact hh.trans_eq (by ring)
  have hyx : x-y∈moveGroup q := by rw [← neg_sub]; exact (moveGroup q).neg_mem hxy
  have hl := hcompare y x hyx
  rw [dist_comm (embed y) (embed x)] at hl
  exact abs_le.mpr ⟨by linarith only [hl],hcompare x y hxy⟩

end
end FiniteRange.Games
