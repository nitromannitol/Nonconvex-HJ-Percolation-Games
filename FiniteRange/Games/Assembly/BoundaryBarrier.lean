import FiniteRange.Games.Assembly.BoundaryHull
import FiniteRange.Games.Assembly.DiscreteBoundarySign

/-! H9 step 4. The local contact, ring hull, outer uniform estimates and
a shifted small ball produce the global support barrier. The resulting
bound contradicts late low averages at the chosen origin. -/
open Set Metric Filter FiniteRange.Shared
open scoped RealInnerProductSpace
namespace FiniteRange.Games
noncomputable section
variable {E X I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [PseudoMetricSpace X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem boundary_support_contradiction (G : Game X I J) (rule : Rule) (pos : X→E)
    (hdist : ∀ x y, dist x y=‖pos x-pos y‖) (p vertex : E) (x₀ z : X) (W : X→ℝ)
    (U V : E→ℝ) {K : Set E} (hK : IsCompact K)
    {D A M δ s H cutoff a τ η ε k₁ k₂ u c ξ T₀ Kext : ℝ}
    (hD : 0<D) (hA : 0<A) (hM : 0≤M) (hδ : 0<δ)
    (hs : 0<s) (hH : 2≤H) (hsD : s+D≤H*s)
    (ha : 0<a) (hτ : 0<τ) (hε : 0≤ε) (hgap : k₁+ε*D≤k₂)
    (hstep : D*τ≤η) (hshort : (M+|k₁|)*τ≤δ)
    (huc : u<k₁) (hc : k₁≤c)
    (hbody : closedBall (0:E) δ⊆K) (hb : ∀ r∈K, ‖r‖≤A)
    (hmove : ∀ x i j, dist (G.next x i j) x≤D)
    (hpay : ∀ x i j, |(G.tilt (fun y => ⟪p,pos y⟫)).reward x i j|≤M)
    (hshift : A*‖pos z-vertex‖≤δ*s/4)
    (hnear : ∀ x, ‖pos x-vertex‖<a*s → ‖pos x-pos z‖≤s ∧ W x<δ*s/4)
    (hcut : s≤cutoff) (hcut₁ : 1≤cutoff)
    (hcutW : A*(s+‖pos z-vertex‖)+δ*s/2≤cutoff)
    (hcontact : BoundaryContact G rule pos p z W c cutoff)
    (hhull : ∀ x, s/H≤dist x z → dist x z≤H*s →
      ∀ r∈K, ⟪r,pos x-pos z⟫+2*δ*dist x z≤W x)
    (herror : ∀ z q : E, q∈K → supportValue K z=⟪q,z⟫ →
      ∀ v : E, ‖v‖≤η*‖z‖ →
        supportValue K (z+v)≤supportValue K z+⟪q,v⟫+ε*‖v‖)
    (hsize : 2≤τ*(a*s)) (hT₀ : T₀≤τ*(a*s)/2) (hKext : 0≤Kext)
    (hfit : ∀ l, a*s≤l → ‖vertex-pos x₀‖+l≤Kext*(τ*l/2))
    (hfront : ∀ r∈frontier K, k₂+ξ≤V (p+r))
    (hgood : BoundaryExteriorGood G rule pos U V p x₀ A ξ T₀ Kext)
    (hlow : ∃ᶠ t : ℕ in atTop, (G.tilt (fun y => ⟪p,pos y⟫)).average rule t x₀<u) :
    False := by
  have hn : K.Nonempty := ⟨0,hbody (mem_closedBall_self hδ.le)⟩
  have hshell : ∀ x, s≤‖pos x-pos z‖ → ‖pos x-pos z‖≤s+D →
      supportValue K (pos x-pos z)+2*δ*‖pos x-pos z‖≤W x := by
    intro x hx₁ hx₂
    obtain ⟨r,hr,he⟩ := support_attained hK hn (pos x-pos z)
    rw [he,← hdist]
    rw [← hdist] at hx₁ hx₂
    exact hhull x ((div_le_self hs.le (by linarith only [hH])).trans hx₁) (hx₂.trans hsD) r hr
  have hcontact' : ∀ x, ‖pos x-pos z‖≤s → W x≤A*(s+‖pos z-vertex‖)+δ*s/2 →
      G.S rule (fun y => ⟪p,pos y-pos z⟫+W y) x+k₁≤⟪p,pos x-pos z⟫+W x := by
    intro x hx₁ hx₂
    have hh := hcontact.2.2 x 1 (by rw [hdist]; exact hx₁.trans hcut)
      (hx₂.trans hcutW) (by decide) (by simpa using hcut₁)
    let f := fun y => ⟪p,pos y⟫+W y
    have heq : (fun y => ⟪p,pos y-pos z⟫+W y) = (fun y => f y+(-⟪p,pos z⟫)) := by
      funext y
      simp only [f,inner_sub_right]
      ring
    rw [heq]
    have hh' := G.S_iterate_add_const rule f (-⟪p,pos z⟫) 1 x
    simp only [Function.iterate_one] at hh hh'
    rw [hh',inner_sub_right]
    dsimp only [f] at *
    rw [Nat.cast_one,mul_one] at hh
    linarith only [hh,hc]
  have hpayeq : (G.tilt (fun y => ⟪p,pos y-pos z⟫)) = G.tilt (fun y => ⟪p,pos y⟫) := by
    unfold Game.tilt
    congr 1
    funext x i j
    simp only [inner_sub_right]
    ring
  have hpay' : ∀ x i j, |(G.tilt (fun y => ⟪p,pos y-pos z⟫)).reward x i j|≤M := by
    rwa [hpayeq]
  obtain ⟨F,hF⟩ := G.discrete_support_barrier rule pos hdist p (pos z) vertex W hK
    hA hD hδ hs ha hτ (by linarith only [hsize]) hM hε hgap hstep hshort hbody hb hmove hcontact.2.1
    hshift hnear hshell hcontact' herror (by
      intro x hx r hr
      let l := ‖pos x-vertex‖
      let t := ⌊τ*l⌋₊
      have hsize' : 2≤τ*l := hsize.trans (mul_le_mul_of_nonneg_left hx hτ.le)
      have hT : T₀≤τ*l/2 := hT₀.trans (by linarith only [mul_le_mul_of_nonneg_left hx hτ.le])
      have hdist' : dist x x₀≤‖vertex-pos x₀‖+l := by
        rw [hdist]
        calc
          _ = ‖(pos x-vertex)+(vertex-pos x₀)‖ := by rw [sub_add_sub_cancel]
          _ ≤ _ := by rw [add_comm]; exact norm_add_le _ _
      obtain ⟨ht,hd⟩ := outer_test_scale hτ ((mul_pos ha hs).trans_le hx) hsize' hKext hT hdist' (hfit l hx)
      have ht' : 0<t := by
        have hh : 1≤t := Nat.le_floor (by rw [Nat.cast_one]; linarith only [hsize'])
        omega
      have hrK := hK.isClosed.frontier_subset hr
      have hlow := (hgood (p+r) x t (by simpa using hb r hrK) ht' ht hd).1
      have hlow' : k₂≤(G.tilt (fun y => ⟪p+r,pos y⟫)).average rule t x := by
        linarith only [hlow,hfront r hr]
      exact (le_div_iff₀ (show 0<(t:ℝ) by exact_mod_cast ht')).mp hlow')
    hpay'
  apply G.support_barrier_excludes_low rule (fun y => ⟪p,pos y-pos z⟫) F x₀ huc (fun n => hF n x₀)
  rwa [hpayeq]

end
end FiniteRange.Games
