import FiniteRange.Games.Assembly.LineBarrierApplication
import FiniteRange.Games.Assembly.HullRingScale

/-! L8–L9 specialization of the shared finite slope hull to ℝ. The final
body has two endpoints; H7 on the chosen sides gives the same shell
margin and the radial test puts the tested endpoint inside the low-slope
cap. Terminal disjointness then forces its effective value above b. -/
open Set Metric FiniteRange.Shared
open scoped RealInnerProductSpace
namespace FiniteRange.Games
noncomputable section

private theorem line_inner (x y : ℝ) : ⟪x,y⟫ = x*y := by
  calc
    ⟪x,y⟫ = ⟪x • (1:ℝ), y • (1:ℝ)⟫ := by simp
    _ = x*y := by rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]; simp

/-- The finite slope body, relative to the tested tilt p. The terminal
frontier avoids all low slopes within distance C of p, and both endpoints
are genuine support points with magnitudes between δ and A=C+1. -/
theorem line_terminal_body (h : ℝ→ℝ) (p b C δ : ℝ)
    (hC : 1≤C) (hδ : 0<δ) (hδ' : δ≤1/8) (hp : h p≤b) :
    ∃ (n : ℕ) (q : ℕ→ℝ) (qMinus qPlus : ℝ),
      SlopeList {q : ℝ | |q|≤C ∧ h (p+q)≤b} 0 δ (C+1) q n ∧
      Disjoint {q : ℝ | |q|≤C ∧ h (p+q)≤b} (frontier (slopeBody (slopeHull q n) δ (C+1))) ∧
      (∀ i≤n, ‖q i‖≤C+1) ∧
      qMinus∈frontier (slopeBody (slopeHull q n) δ (C+1)) ∧
      qPlus∈frontier (slopeBody (slopeHull q n) δ (C+1)) ∧
      -(C+1)≤qMinus ∧ qMinus≤ -δ ∧ δ≤qPlus ∧ qPlus≤C+1 := by
  let A := C+1
  let L := {q : ℝ | |q|≤C ∧ h (p+q)≤b}
  have hA : 0<A := by dsimp [A]; linarith
  have h0 : (0:ℝ)∈L := by simp [L,hp,show 0≤C by linarith]
  obtain ⟨n,q,hlist,hdis⟩ := terminal_slopes h0 hA hδ (fun x hx => by rw [Real.norm_eq_abs]; dsimp [A]; linarith [hx.1])
  have hq : ∀ i≤n, ‖q i‖≤C := fun i hi => by simpa [Real.norm_eq_abs] using (hlist.low i hi).1
  let K := slopeBody (slopeHull q n) δ A
  have hKh := slopeHull_compact q n
  have h0h : (0:ℝ)∈slopeHull q n := hlist.start ▸ slopeHull_mem q (Nat.zero_le n)
  have hn : (slopeHull q n).Nonempty := ⟨0,h0h⟩
  have hK : IsCompact K := compact_body hδ hKh hn
    (fun x hx => (slopeHull_bound hq x hx).trans (by dsimp [A]; linarith))
  have hball : closedBall (0:ℝ) δ ⊆ K := by
    intro x hx
    have hx' : ‖x‖≤δ := by simpa [Metric.mem_closedBall] using hx
    have hd := (infDist_le_dist_of_mem (x := x) h0h).trans_eq (dist_zero_right x)
    apply (show Shared.gauge (slopeHull q n) δ A x≤2*δ from ?_)
    unfold Shared.gauge
    have hA' : ‖x‖≤A := by exact hx'.trans (by unfold A; linarith)
    linarith [gauge_penalty hA hδ hA',hd]
  have hbound (x : ℝ) (hx : x∈K) : ‖x‖≤A := by
    obtain ⟨y,hy,he⟩ := hKh.exists_infDist_eq_dist hn x
    have h := body_near hδ hx
    rw [he,dist_eq_norm] at h
    have hh := norm_add_le (x-y) y
    rw [sub_add_cancel] at hh
    change ‖x‖ ≤ C+1
    linarith [slopeHull_bound hq y hy]
  have hKn : K.Nonempty := ⟨0,hball (mem_closedBall_self hδ.le)⟩
  obtain ⟨qMinus,hqm,hmin⟩ := hK.exists_isMinOn hKn continuous_id.continuousOn
  obtain ⟨qPlus,hqp,hmax⟩ := hK.exists_isMaxOn hKn continuous_id.continuousOn
  have hfMinus : qMinus∈frontier K := by
    apply support_frontier hK hqm (show (-1:ℝ)≠0 by norm_num)
    obtain ⟨x,hx,hval⟩ := support_attained hK hKn (-1:ℝ)
    rw [hval,line_inner,line_inner]
    have hh := inner_le_support hK hqm (-1:ℝ)
    rw [hval,line_inner,line_inner] at hh
    linarith [show qMinus ≤ x from hmin hx]
  have hfPlus : qPlus∈frontier K := by
    apply support_frontier hK hqp (show (1:ℝ)≠0 by norm_num)
    obtain ⟨x,hx,hval⟩ := support_attained hK hKn (1:ℝ)
    rw [hval,line_inner,line_inner]
    have hh := inner_le_support hK hqp (1:ℝ)
    rw [hval,line_inner,line_inner] at hh
    linarith [show x ≤ qPlus from hmax hx]
  have hδm : (-δ:ℝ)∈K := hball (by simp [Metric.mem_closedBall,Real.norm_eq_abs,abs_of_pos hδ])
  have hδp : δ∈K := hball (by simp [Metric.mem_closedBall,Real.norm_eq_abs,abs_of_pos hδ])
  refine ⟨n,q,qMinus,qPlus,hlist,hdis,fun i hi => (hq i hi).trans (by linarith),hfMinus,hfPlus,?_⟩
  exact ⟨(abs_le.mp (by simpa [Real.norm_eq_abs] using hbound qMinus hqm)).1,hmin hδm,hmax hδp,
    (abs_le.mp (by simpa [Real.norm_eq_abs] using hbound qPlus hqp)).2⟩

namespace Game
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- H7 on the retained sides of the centered line. The contact test and
exterior tests are precisely the H7 integer ages. Use factor 2 after all
narrowings, so the last shell [r,r+D] lies inside. -/
theorem line_hull_shell (G : Game ℤ I J) (rule : Rule)
    (hdist : ∀ x y : ℤ, dist x y=|((y-x:ℤ):ℝ)|) (W : ℤ→ℝ)
    (both : Prop) [Decidable both]
    {D A r b c δ : ℝ} {n : ℕ} {q : ℕ→ℝ} {Low : Set ℝ} {qMinus qPlus : ℝ}
    (hD : 0<D) (hmove : ∀ x i j, dist (G.next x i j) x≤D)
    (hA : 2≤A) (hr : 0<r) (hsize : 64*D≤r/(2^(n+1)*2))
    (hbc : b<c) (hδ : 0<δ) (hδ' : δ≤1/8) (hgap : 4*δ≤(c-b)/(128*D))
    (hlist : SlopeList Low 0 δ A q n) (hq : ∀ i≤n, ‖q i‖≤A)
    (hqm : qMinus∈slopeBody (slopeHull q n) δ A) (hqp : qPlus∈slopeBody (slopeHull q n) δ A)
    (hW : ∀ z, 0≤W z) (ball : ℤ→ℕ→Finset ℤ) (hball : ∀ x k y, y∈ball x k ↔ dist y x≤D*k)
    (hcontact : ∀ x : ℤ, both ∨ 0≤x → DiscreteBand r (2^(n+1)*2) 0 (x:ℝ) →
      W x≤(A+1)*|(x:ℝ)| →
      (G.S rule)^[⌊|(x:ℝ)|/(32*D)⌋₊] W x≤W x-c*(⌊|(x:ℝ)|/(32*D)⌋₊:ℝ))
    (hlow : ∀ x : ℤ, both ∨ 0≤x → DiscreteBand r (2^(n+1)*2) 0 (x:ℝ) →
      ∀ i≤n, (G.tilt (fun z : ℤ => q i*(z:ℝ))).total rule ⌊|(x:ℝ)|/(32*D)⌋₊ x≤
        (b+c)/2*(⌊|(x:ℝ)|/(32*D)⌋₊:ℝ)) :
    ∀ x : ℤ, both ∨ 0≤x → r/2≤|(x:ℝ)| → |(x:ℝ)|≤2*r →
      lineSupport qMinus qPlus x+2*δ*|(x:ℝ)|≤W x := by
  let side := fun x : ℤ => both ∨ 0≤x
  have hmetric (x y : ℤ) : dist x y=‖(x:ℝ)-(y:ℝ)‖ := by
    rw [hdist,Int.cast_sub,Real.norm_eq_abs,abs_sub_comm]
  have hside : ∀ x y : ℤ, side x → dist y x≤‖(x:ℝ)-(0:ℝ)‖/8 → side y := by
    intro x y hx hy
    rcases hx with hb | hx
    · exact Or.inl hb
    · apply Or.inr
      have hx' : 0≤(x:ℝ) := by exact_mod_cast hx
      rw [hdist,Int.cast_sub,sub_zero,Real.norm_eq_abs,abs_of_nonneg hx'] at hy
      exact_mod_cast (show 0≤(y:ℝ) by linarith [(abs_le.mp hy).2])
  have hh := G.discrete_hull_margin rule (fun x : ℤ => (x:ℝ)) hmetric (0:ℝ) (0:ℝ) W
    (J₀ := 2^(n+1)*2) hD hmove hA hr (by positivity) hsize hbc hδ hδ' hgap hlist hq hW ball hball side hside
    (fun x hx hband hW => by simpa [line_inner,Real.norm_eq_abs,mul_comm] using hcontact x hx (by simpa using hband) (by simpa [Real.norm_eq_abs] using hW))
    (fun x hx hband i hi => by simpa [line_inner,Real.norm_eq_abs,mul_comm] using hlow x hx (by simpa using hband) i hi)
  intro x hx hlo hhi
  have hband : DiscreteBand r (2^(n+1)*2) (n+1) ((x:ℝ)-0) := by
    apply (final_discrete_band (by norm_num : (0:ℝ)<2)).mpr
    simpa [Real.norm_eq_abs] using And.intro hlo hhi
  unfold lineSupport
  split_ifs
  · simpa [line_inner,Real.norm_eq_abs,mul_comm] using hh x hx hband qPlus hqp
  · simpa [line_inner,Real.norm_eq_abs,mul_comm] using hh x hx hband qMinus hqm

end Game

/-- The shell test at the positive endpoint puts it strictly within the
low-slope cap; terminality then forces its effective value above b. -/
theorem line_positive_endpoint (h : ℝ→ℝ) (p b C δ : ℝ) {r : ℕ} (hr : 0<r)
    {qPlus W : ℝ} (hδ : 0<δ) (hqp : δ≤qPlus)
    (hheight : W≤C*(r:ℝ)) (hhull : qPlus*(r:ℝ)+2*δ*(r:ℝ)≤W)
    (hterminal : ¬ (|qPlus|≤C ∧ h (p+qPlus)≤b)) : b<h (p+qPlus) := by
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hc : qPlus+2*δ≤C := le_of_mul_le_mul_right (by nlinarith) hr'
  by_contra! h
  exact hterminal ⟨by rw [abs_of_nonneg (hδ.le.trans hqp)]; linarith,h⟩

theorem line_negative_endpoint (h : ℝ→ℝ) (p b C δ : ℝ) {r : ℕ} (hr : 0<r)
    {qMinus W : ℝ} (hδ : 0<δ) (hqm : qMinus≤ -δ)
    (hheight : W≤C*(r:ℝ)) (hhull : qMinus*(-(r:ℝ))+2*δ*(r:ℝ)≤W)
    (hterminal : ¬ (|qMinus|≤C ∧ h (p+qMinus)≤b)) : b<h (p+qMinus) := by
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hc : -qMinus+2*δ≤C := le_of_mul_le_mul_right (by nlinarith) hr'
  by_contra! h
  exact hterminal ⟨by rw [abs_of_nonpos (by linarith)]; linarith,h⟩

end
end FiniteRange.Games
