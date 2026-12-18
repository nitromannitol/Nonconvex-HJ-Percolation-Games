import FiniteRange.Games.Assembly.DiscreteSupport

/-! H9: patch the inner record contact and outer shifted support, and
induct on every integer age. No ergodic or probability hypotheses enter
the induction. The positive inner ball and shell are provided by H7 and
the ordered-cone displacement. -/
open Set Metric FiniteRange.Shared
open scoped RealInnerProductSpace
namespace FiniteRange.Games
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Game
variable {X I J : Type*} [PseudoMetricSpace X]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- The patched support barrier gives a bound uniform over age and site.
The low exterior estimates are used on precisely the floor-scaled age,
while the small age branch only needs the deterministic reward bound. -/
theorem discrete_support_barrier (G : Game X I J) (rule : Rule)
    (pos : X → E) (hmetric : ∀ x y, dist x y = ‖pos x-pos y‖)
    (p center vertex : E) (W : X → ℝ) {K : Set E}
    (hK : IsCompact K)
    {A D δ s a τ η ε k₁ k₂ M : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hδ : 0 < δ) (hs : 0 < s) (ha : 0 < a)
    (hτ : 0 < τ) (hsize : 1 ≤ τ*(a*s)) (hM : 0 ≤ M)
    (hε : 0 ≤ ε) (hgap : k₁+ε*D ≤ k₂) (hstep : D*τ ≤ η)
    (hshort : (M+|k₁|)*τ ≤ δ)
    (hbody : closedBall (0:E) δ ⊆ K) (hb : ∀ q ∈ K, ‖q‖ ≤ A)
    (hmove : ∀ x i j, dist (G.next x i j) x ≤ D)
    (hW : ∀ x, 0 ≤ W x)
    (hshift : A*‖center-vertex‖ ≤ δ*s/4)
    (hnear : ∀ x, ‖pos x-vertex‖ < a*s →
      ‖pos x-center‖ ≤ s ∧ W x < δ*s/4)
    (hshell : ∀ x, s ≤ ‖pos x-center‖ → ‖pos x-center‖ ≤ s+D →
      supportValue K (pos x-center)+2*δ*‖pos x-center‖ ≤ W x)
    (hcontact : ∀ x, ‖pos x-center‖ ≤ s → W x ≤ A*(s+‖center-vertex‖)+δ*s/2 →
      G.S rule (fun y => ⟪p,pos y-center⟫+W y) x+k₁ ≤ ⟪p,pos x-center⟫+W x)
    (herror : ∀ z q : E, q ∈ K → supportValue K z = ⟪q,z⟫ →
      ∀ v : E, ‖v‖ ≤ η*‖z‖ →
        supportValue K (z+v) ≤ supportValue K z + ⟪q,v⟫ + ε*‖v‖)
    (hlow : ∀ x, a*s ≤ ‖pos x-vertex‖ → ∀ q ∈ frontier K,
      k₂*(⌊τ*‖pos x-vertex‖⌋₊:ℝ) ≤
        (G.tilt (fun y => ⟪p+q,pos y⟫)).total rule ⌊τ*‖pos x-vertex‖⌋₊ x)
    (hpay : ∀ x i j, |(G.tilt (fun y => ⟪p,pos y-center⟫)).reward x i j| ≤ M) :
    ∃ F : X → ℝ, ∀ n : ℕ, ∀ x, (G.S rule)^[n] (fun y => ⟪p,pos y-center⟫) x+k₁*n ≤ F x := by
  let ell := fun x => ⟪p,pos x-center⟫
  let w := fun x => ell x+W x
  let g := fun x => ell x+supportValue K (pos x-vertex)
  let m := δ*s/2
  let F := fun x => if ‖pos x-center‖ ≤ s then min (w x) (g x+m) else g x+m
  have hn : K.Nonempty := ⟨0,hbody (mem_closedBall_self hδ.le)⟩
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hg : ∀ x, ell x+δ*‖pos x-vertex‖ ≤ g x := by
    intro x
    have h := support_lower hK hbody hδ (pos x-vertex)
    simpa [g] using add_le_add_left h (ell x)
  have hFg : ∀ x, F x ≤ g x+m := by
    intro x
    dsimp [F]
    split_ifs
    · exact min_le_right _ _
    · rfl
  have hFw : ∀ x, ‖pos x-center‖ ≤ s+D → F x ≤ w x := by
    intro x hx
    dsimp [F]
    split_ifs with h
    · exact min_le_left _ _
    · have hshell' := hshell x (le_of_not_ge h) hx
      have hshift' := support_shift_le hK hn hb (pos x-center) (pos x-vertex)
      rw [show pos x-vertex-(pos x-center)=center-vertex by abel] at hshift'
      dsimp [w,g,m]
      linarith [mul_pos hδ hs,mul_le_mul_of_nonneg_left (le_of_not_ge h) hδ.le]
  have hFell : ∀ x, ell x ≤ F x := by
    intro x
    have hw : ell x ≤ w x := by dsimp [w]; linarith [hW x]
    have hg' : ell x ≤ g x+m := by linarith [hg x,mul_nonneg hδ.le (norm_nonneg (pos x-vertex))]
    dsimp [F]
    split_ifs
    · exact le_min hw hg'
    · exact hg'
  refine ⟨F,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x
    by_cases hn0 : n=0
    · subst n
      simpa using hFell x
    by_cases hfirst : ‖pos x-center‖ ≤ s ∧ w x ≤ g x+m
    · have hFx : F x = w x := by simp [F,hfirst.1,min_eq_left hfirst.2]
      have hlast : n-1 < n := by omega
      have hcmp := G.S_iterate_local_le rule hmove
        (f := fun y => (G.S rule)^[n-1] ell y+k₁*((n-1:ℕ):ℝ)) (g := w) 1 x (by
        intro y hy
        have htri := norm_add_le (pos y-pos x) (pos x-center)
        rw [sub_add_sub_cancel] at htri
        rw [hmetric] at hy
        simp only [Nat.cast_one,mul_one] at hy
        exact (ih (n-1) hlast y).trans (hFw y (by linarith [hfirst.1])))
      rw [G.S_iterate_add_const,← Function.iterate_add_apply] at hcmp
      have hsum : 1+(n-1)=n := by omega
      rw [hsum] at hcmp
      have hWsmall : W x ≤ A*(s+‖center-vertex‖)+δ*s/2 := by
        have hrad := support_radial_upper hK hn hb (pos x-vertex)
        have htri := norm_add_le (pos x-center) (center-vertex)
        rw [sub_add_sub_cancel] at htri
        have h := mul_le_mul_of_nonneg_left (show ‖pos x-vertex‖ ≤ s+‖center-vertex‖ by
          linarith [hfirst.1]) hA.le
        have hh := hfirst.2
        dsimp [w,g,m] at hh
        linarith
      have hc := hcontact x hfirst.1 hWsmall
      have hc' : (G.S rule)^[1] w x+k₁ ≤ w x := by simpa [w] using hc
      have hcast : ((n-1:ℕ):ℝ) = n-1 := by rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
      rw [hcast] at hcmp
      change (G.S rule)^[n] ell x+k₁*n ≤ F x
      rw [hFx]
      nlinarith only [hcmp,hc']
    · have hFx : F x = g x+m := by
        by_cases hx : ‖pos x-center‖ ≤ s
        · have hh : g x+m ≤ w x := le_of_not_ge (fun h => hfirst ⟨hx,h⟩)
          simp [F,hx,min_eq_right hh]
        · simp [F,hx]
      have hfar : a*s ≤ ‖pos x-vertex‖ := by
        by_contra! h
        obtain ⟨hx,hw⟩ := hnear x h
        apply hfirst
        refine ⟨hx,?_⟩
        have hh := hg x
        dsimp [w,m]
        linarith [mul_nonneg hδ.le (norm_nonneg (pos x-vertex)),mul_pos hδ hs]
      let l := ‖pos x-vertex‖
      let t := ⌊τ*l⌋₊
      have hl : 0 < l := (mul_pos ha hs).trans_le hfar
      have htt : (t:ℝ) ≤ τ*l := Nat.floor_le (by positivity)
      have ht1 : 1 ≤ t := by
        apply Nat.le_floor
        simpa using hsize.trans (mul_le_mul_of_nonneg_left hfar hτ.le)
      by_cases hnt : t ≤ n
      · have hlast : n-t < n := by omega
        have hcmp := G.S_iterate_local_le rule hmove
          (f := fun y => (G.S rule)^[n-t] ell y+k₁*((n-t:ℕ):ℝ))
          (g := fun y => g y+m) t x (fun y _ => (ih (n-t) hlast y).trans (hFg y))
        rw [G.S_iterate_add_const,G.S_iterate_add_const,← Function.iterate_add_apply] at hcmp
        rw [show t+(n-t)=n by omega,Nat.cast_sub hnt] at hcmp
        have hlocal := G.support_tangent_step rule pos hmetric p center vertex hK hn hε hgap
          hmove herror x t (norm_pos_iff.mp hl)
          ((mul_le_mul_of_nonneg_left htt hD.le).trans (by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hstep (norm_nonneg _))) (hlow x hfar)
        change (G.S rule)^[t] g x+k₁*t ≤ g x at hlocal
        change (G.S rule)^[n] ell x+k₁*n ≤ F x
        rw [hFx]
        nlinarith only [hcmp,hlocal]
      · have hn' : (n:ℝ) ≤ t := by exact_mod_cast (le_of_not_ge hnt)
        have htotal := (G.tilt ell).total_bound rule hpay n x
        have hval := (abs_le.mp htotal).1
        change (G.S rule)^[n] ell x+k₁*n ≤ F x
        rw [G.dual_iterate_affine,hFx]
        have hnt' := mul_le_mul_of_nonneg_left (hn'.trans htt) (show 0 ≤ M+|k₁| by positivity)
        have hh := mul_le_mul_of_nonneg_right hshort (norm_nonneg (pos x-vertex))
        have hk := mul_le_mul_of_nonneg_right (le_abs_self k₁) (show (0:ℝ) ≤ n by positivity)
        have hgl := hg x
        change ell x+δ*l ≤ g x at hgl
        change (M+|k₁|)*τ*l ≤ δ*l at hh
        nlinarith only [hval,hnt',hh,hk,hgl,hm]

end Game
end
end FiniteRange.Games
