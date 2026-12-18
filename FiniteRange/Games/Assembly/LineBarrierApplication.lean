import FiniteRange.Games.Assembly.RestrictedBarrier
import FiniteRange.Games.Assembly.DiscreteBoundarySign

/-! L8–L9 final deterministic line barrier. Relative to the tested tilt,
the compact slope body's support is the maximum of its two endpoint
planes, hence affine on each side. The shell margin joins it to the
contact height; right-only play retains the chosen lower offsets or the
extended corrector on the left. -/
open Set Filter
namespace FiniteRange.Games
noncomputable section

/-- Support of the one-dimensional relative slope interval. -/
def lineSupport (qMinus qPlus : ℝ) (z : ℤ) : ℝ := if 0≤z then qPlus*z else qMinus*z

theorem lineSupport_lower {qMinus qPlus δ : ℝ} (hm : qMinus≤ -δ) (hp : δ≤qPlus) (z : ℤ) :
    δ*|(z:ℝ)|≤lineSupport qMinus qPlus z := by
  unfold lineSupport
  split_ifs with h
  · rw [abs_of_nonneg (by exact_mod_cast h)]
    exact mul_le_mul_of_nonneg_right hp (by exact_mod_cast h)
  · rw [abs_of_nonpos (by exact_mod_cast (le_of_not_ge h))]
    nlinarith [mul_le_mul_of_nonneg_right hm (show 0≤ -(z:ℝ) by exact_mod_cast (by omega : 0≤ -z))]

/-- The near-center contact branch persists under a height error E₀
provided that error and the chosen inner fraction are small compared
with the shell margin δr. -/
theorem line_inner_height {C δ r a E₀ : ℝ} (hC : 0<C) (hδ : 0<δ)
    (hr : 0<r) (ha : a≤1) (ha' : a≤δ/(4*C)) (hE : E₀≤δ*r/(4*C))
    {x : ℤ} {W qMinus qPlus : ℝ} (hx : |(x:ℝ)|<a*r) (hW : W≤C*(|(x:ℝ)|+E₀))
    (hm : qMinus≤ -δ) (hp : δ≤qPlus) :
    |(x:ℝ)|≤r ∧ W≤lineSupport qMinus qPlus x+δ*r := by
  have hx' : |(x:ℝ)|≤r := hx.le.trans (by simpa using mul_le_mul_of_nonneg_right ha hr.le)
  have hCa := (le_div_iff₀ (by positivity : 0<4*C)).mp ha'
  have hCE := (le_div_iff₀ (by positivity : 0<4*C)).mp hE
  have htri := mul_le_mul_of_nonneg_left hx.le hC.le
  have hscale := mul_le_mul_of_nonneg_right hCa hr.le
  have hnonneg := lineSupport_lower hm hp x
  exact ⟨hx',by nlinarith [mul_nonneg hδ.le (abs_nonneg (x:ℝ)),mul_pos hδ hr]⟩

namespace Game
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Compose the inner contact, retained domain, shell and exact exterior
plane tests. W is already the tilted height, so the initial datum is
zero. The lower cutoff a*r guarantees the actual integer exterior age
is positive and its full local ball stays on the same side. -/
theorem line_barrier_application (G : Game ℤ I J) (rule : Rule) (W : ℤ → ℝ)
    (L : Set ℤ) (rightOnly : Prop) [Decidable rightOnly]
    {qMinus qPlus δ r a τ D M k₁ k₂ : ℝ} {k : ℤ}
    (hδ : 0<δ) (hr : 0<r) (_ha : 0<a) (hτ : 0<τ) (hD : 0<D) (hM : 0≤M)
    (hk : 1≤k) (hkr : (k:ℝ)+D≤r) (hsize : 1≤τ*(a*r)) (hkfar : 2*(k:ℝ)≤a*r)
    (htau : D*τ≤1/4) (hshort : (M+|k₁|)*τ≤δ) (hgap : k₁≤k₂)
    (hm : qMinus≤ -δ) (hp : δ≤qPlus)
    (hdist : ∀ x y : ℤ, dist x y=|((y-x:ℤ):ℝ)|)
    (hmove : ∀ x i j, dist (G.next x i j) x≤D)
    (hpay : ∀ x i j, |G.reward x i j|≤M)
    (hW : ∀ x, 0≤W x) (hL : ∀ x, ¬ rightOnly ∨ k≤x → x∈L)
    (hshell : ∀ x∈L, ¬ (rightOnly ∧ x<k) → r≤|(x:ℝ)| → |(x:ℝ)|≤r+D →
      lineSupport qMinus qPlus x+δ*r≤W x)
    (hnear : ∀ x∈L, |(x:ℝ)|<a*r → ¬ (rightOnly ∧ x<k) →
      |(x:ℝ)|≤r ∧ W x≤lineSupport qMinus qPlus x+δ*r)
    (hcontact : ∀ x∈L, (rightOnly ∧ x<k) ∨ (|(x:ℝ)|≤r ∧ W x≤lineSupport qMinus qPlus x+δ*r) →
      G.S rule W x+k₁≤W x)
    (hclosure : ∀ x∈L, (rightOnly ∧ x<k) ∨ (|(x:ℝ)|≤r ∧ W x≤lineSupport qMinus qPlus x+δ*r) →
      ∀ y, G.ControlledSuccessor rule W x y → y∈L)
    (hlow : ∀ x∈L, a*r≤|(x:ℝ)| → ¬ (rightOnly ∧ x<k) →
      let q := if 0≤x then qPlus else qMinus
      k₂*(⌊τ*|(x:ℝ)|⌋₊:ℝ)≤(G.tilt (fun y : ℤ => q*(y:ℝ))).total rule ⌊τ*|(x:ℝ)|⌋₊ x) :
    ∃ F : ℤ → ℝ, ∀ n : ℕ, (G.S rule)^[n] (fun _ => 0) k+k₁*n≤F k := by
  let g := fun x => lineSupport qMinus qPlus x+δ*r
  let first := fun (x : ℤ) => (rightOnly ∧ x<k) ∨ (|(x:ℝ)|≤r ∧ W x≤g x)
  let F := fun x => if rightOnly ∧ x<k then W x else if |(x:ℝ)|≤r then min (W x) (g x) else g x
  let age := fun (x : ℤ) => ⌊τ*|(x:ℝ)|⌋₊
  have hgs (x : ℤ) : δ*|(x:ℝ)|≤g x := (lineSupport_lower hm hp x).trans
    (le_add_of_nonneg_right (mul_nonneg hδ.le hr.le))
  have hgn (x : ℤ) : 0≤g x := (mul_nonneg hδ.le (abs_nonneg _)).trans (hgs x)
  have hF0 (x : ℤ) : 0≤F x := by
    dsimp [F]
    split_ifs
    · exact hW x
    · exact le_min (hW x) (hgn x)
    · exact hgn x
  have hFg : ∀ x, ¬ (rightOnly ∧ x<k) → F x≤g x := by
    intro x hx
    dsimp [F]
    simp only [if_neg hx]
    split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  have hFw : ∀ x∈L, |(x:ℝ)|≤r+D → F x≤W x := by
    intro x hx hxd
    dsimp [F]
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact min_le_left _ _
    · exact hshell x hx h₁ (le_of_not_ge h₂) hxd
  have hctrl_move (x y : ℤ) (h : G.ControlledSuccessor rule W x y) : dist y x≤D := by
    unfold ControlledSuccessor at h
    split_ifs at h
    · obtain ⟨j,h | h⟩ := h <;> rw [h] <;> exact hmove x _ j
    · obtain ⟨j,rfl⟩ := h
      exact hmove x _ j
  refine ⟨F,fun n => G.restricted_barrier_induction rule L (fun _ => 0) W g F first age hmove
    (fun x _ => hF0 x) ?_ ?_ ?_ n k (hL _ (Or.inr le_rfl))⟩
  · intro x hx hfirst
    have hFx : F x=W x := by
      rcases hfirst with h | ⟨h₁,h₂⟩
      · simp [F,h]
      · by_cases hp : rightOnly ∧ x<k
        · simp [F,hp]
        · simp [F,hp,h₁,min_eq_left h₂]
    exact ⟨hFx,hcontact x hx hfirst,fun y hy => by
      have hyL := hclosure x hx hfirst y hy
      have hm := hctrl_move x y hy
      rw [dist_comm,hdist] at hm
      rcases hfirst with hp | ⟨h₁,h₂⟩
      · by_cases hy' : rightOnly ∧ y<k
        · exact ⟨hyL,by simp [F,hy']⟩
        · have hyk : k≤y := le_of_not_gt (fun h => hy' ⟨hp.1,h⟩)
          have hx' : (x:ℝ)<k := by exact_mod_cast hp.2
          have hyk' : (k:ℝ)≤y := by exact_mod_cast hyk
          have hdist' := (abs_le.mp hm).2
          push_cast at hdist'
          have hyabs : |(y:ℝ)|≤r+D := by rw [abs_of_nonneg (by exact_mod_cast (show 0≤y by omega))]; linarith
          exact ⟨hyL,hFw y hyL hyabs⟩
      · have htri := abs_sub_abs_le_abs_sub (y:ℝ) (x:ℝ)
        push_cast at hm
        exact ⟨hyL,hFw y hyL (by linarith [htri])⟩⟩
  · intro x hx hf
    have hprot : ¬ (rightOnly ∧ x<k) := fun h => hf (Or.inl h)
    have hfar : a*r≤|(x:ℝ)| := by
      by_contra! h
      exact hf (Or.inr (hnear x hx h hprot))
    have hFx : F x=g x := by
      by_cases hx' : |(x:ℝ)|≤r
      · have hh : g x≤W x := le_of_not_ge (fun h => hf (Or.inr ⟨hx',h⟩))
        simp [F,hprot,hx',min_eq_right hh]
      · simp [F,hprot,hx']
    let t := age x
    have ht : 0<t := by
      have h : 1≤τ*|(x:ℝ)| := hsize.trans (mul_le_mul_of_nonneg_left hfar hτ.le)
      have hh : 1≤t := Nat.le_floor (by simpa using h)
      omega
    have ht' : (t:ℝ)≤τ*|(x:ℝ)| := Nat.floor_le (by positivity)
    have hdtime : D*(t:ℝ)≤|(x:ℝ)|/4 := by
      have hh := mul_le_mul_of_nonneg_left ht' hD.le
      nlinarith [mul_le_mul_of_nonneg_right htau (abs_nonneg (x:ℝ))]
    have hsameside (y : ℤ) (hy : dist y x≤D*t) : (0≤x ↔ 0≤y) ∧ (rightOnly → k≤y) := by
      have hclose := hy.trans hdtime
      rw [dist_comm,hdist] at hclose
      push_cast at hclose
      by_cases hx0 : 0≤x
      · have hx0' : 0≤(x:ℝ) := by exact_mod_cast hx0
        rw [abs_of_nonneg hx0'] at hclose
        have hy0 : 0≤(y:ℝ) := by linarith [(abs_le.mp hclose).1]
        refine ⟨⟨fun _ => by exact_mod_cast hy0,fun _ => hx0⟩,?_⟩
        intro _
        have hfar' : 2*(k:ℝ)≤(x:ℝ) := hkfar.trans (by rw [abs_of_nonneg hx0'] at hfar; exact hfar)
        exact_mod_cast (show (k:ℝ)≤y by linarith [(abs_le.mp hclose).1])
      · have hx0' : (x:ℝ)<0 := by exact_mod_cast (lt_of_not_ge hx0)
        rw [abs_of_neg hx0'] at hclose
        have hy0 : (y:ℝ)<0 := by linarith [(abs_le.mp hclose).2]
        exact ⟨⟨fun h => (hx0 h).elim,fun h => (hy0.not_ge (by exact_mod_cast h)).elim⟩,
          fun h => (hprot ⟨h,by omega⟩).elim⟩
    let q := if 0≤x then qPlus else qMinus
    let ell := fun y : ℤ => q*(y:ℝ)
    have hlow' : k₂*(t:ℝ)≤(G.tilt ell).total rule t x := hlow x hx hfar hprot
    have hlocal : ∀ y, dist y x≤D*t → g y=ell y+δ*r := by
      intro y hy
      have hs := (hsameside y hy).1
      dsimp [g,lineSupport,ell,q]
      simp only [← hs,ite_mul]
    have hxg : g x=ell x+δ*r := hlocal x (by simp; positivity)
    have houter' := G.affine_support_step rule hmove ell g (δ*r) x t
      (fun y hy => (hlocal y hy).le) hxg (le_trans (mul_le_mul_of_nonneg_right hgap (by positivity)) hlow')
    refine ⟨hFx,ht,houter',fun y hy => ?_⟩
    have hs := (hsameside y hy).2
    have hyL := hL y (by by_cases hr : rightOnly; exact Or.inr (hs hr); exact Or.inl hr)
    exact ⟨hyL,hFg y (fun h => h.2.not_ge (hs h.1))⟩
  · intro x hx hf n hn
    have hprot : ¬ (rightOnly ∧ x<k) := fun h => hf (Or.inl h)
    have hFx : F x=g x := by
      by_cases hx' : |(x:ℝ)|≤r
      · have hh : g x≤W x := le_of_not_ge (fun h => hf (Or.inr ⟨hx',h⟩))
        simp [F,hprot,hx',min_eq_right hh]
      · simp [F,hprot,hx']
    rw [hFx]
    have ht' : (age x:ℝ)≤τ*|(x:ℝ)| := Nat.floor_le (by positivity)
    have hnt : (n:ℝ)≤τ*|(x:ℝ)| := (show (n:ℝ)≤(age x:ℝ) by exact_mod_cast hn.le).trans ht'
    have he : G.tilt (fun _ => 0)=G := by cases G; simp [Game.tilt]
    have hh := G.affine_short_age_bound rule (fun _ => 0) x hM (abs_nonneg (x:ℝ)) hτ.le
      (fun x i j => by rw [he]; exact hpay x i j) hshort hnt
    rw [zero_add] at hh
    exact hh.trans (hgs x)

end Game
end
end FiniteRange.Games
