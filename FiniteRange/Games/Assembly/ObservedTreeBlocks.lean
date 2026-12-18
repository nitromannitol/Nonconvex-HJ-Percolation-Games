import FiniteRange.Games.Assembly.ObservedTreeDiscount
import FiniteRange.Games.BlockLimit

/-! O3/H10 for an observed turn tree. Transfer a single proportional
horizon block to the actual infinite normalized discount. -/
namespace FiniteRange.Games
noncomputable section
namespace TurnTree
variable {A X : Type*} [AddCommGroup X]

theorem discountTrunc_total_error (tree : TurnTree A) (q : A→X) (g : X→A→ℝ)
    {r M : ℝ} (hr : 0≤r) (hr' : r≤1) (hM : 0≤M) (hg : ∀ x l, |g x l|≤M)
    (n : ℕ) (x : X) :
    |tree.discountTrunc q g r n x-r*tree.total q g n x|≤M*r^2*(n:ℝ)^2 := by
  have hs := sub_nonneg.mpr hr'
  have hs' : 1-r≤1 := by linarith
  induction n generalizing x with
  | zero => simp [discountTrunc,weightedValue,total]
  | succ n ih =>
    have hscale : r*tree.total q g (n+1) x=
        tree.value (fun l => r*(g x l+tree.total q g n (x+q l))) := by
      simpa only [total,add_zero] using
        (tree.value_affine (fun l => g x l+tree.total q g n (x+q l)) r 0 hr).symm
    rw [hscale]
    change |tree.value (fun l => r*g x l+(1-r)*tree.discountTrunc q g r n (x+q l))-
      tree.value (fun l => r*(g x l+tree.total q g n (x+q l)))|≤_
    apply tree.value_abs_sub_le
    intro l
    let y := x+q l
    change |r*g x l+(1-r)*tree.discountTrunc q g r n y-
      r*(g x l+tree.total q g n y)|≤_
    rw [show r*g x l+(1-r)*tree.discountTrunc q g r n y-r*(g x l+tree.total q g n y)=
      (tree.discountTrunc q g r n y-r*tree.total q g n y)-r*tree.discountTrunc q g r n y by ring]
    have hbnd : |tree.discountTrunc q g r n y|≤r*M*(n:ℝ) :=
      (tree.weightedValue_bound q g hr hs hg n y).trans
        (mul_le_mul_of_nonneg_left (weightMass_le_nat hs hs' n) (mul_nonneg hr hM))
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ M*r^2*(n:ℝ)^2+r*(r*M*n) := by
        rw [abs_mul,abs_of_nonneg hr]
        exact add_le_add (ih y) (mul_le_mul_of_nonneg_left hbnd hr)
      _ ≤ _ := by
        push_cast
        nlinarith [mul_nonneg (mul_nonneg hM (sq_nonneg r)) (Nat.cast_nonneg (α:=ℝ) n),
          mul_nonneg hM (sq_nonneg r)]

theorem discountTrunc_average_error (tree : TurnTree A) (q : A→X) (g : X→A→ℝ)
    {r M : ℝ} (hr : 0≤r) (hr' : r≤1) (hM : 0≤M) (hg : ∀ x l, |g x l|≤M)
    {m : ℕ} (hm : 0<m) (x : X) :
    |tree.discountTrunc q g r m x-(1-(1-r)^m)*(tree.total q g m x/m)|≤2*M*r^2*(m:ℝ)^2 := by
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hscale : r*tree.total q g m x=(r*m)*(tree.total q g m x/m) := by field_simp
  have hmass := discountMass_error hr hr' m
  have havg : |tree.total q g m x/m|≤M := by
    rw [abs_div,abs_of_pos hm',div_le_iff₀ hm']
    exact tree.total_bound q g hg m x
  calc
    _ = |(tree.discountTrunc q g r m x-r*tree.total q g m x)+
      (r*m-(1-(1-r)^m))*(tree.total q g m x/m)| := by rw [hscale]; congr 1; ring
    _ ≤ |tree.discountTrunc q g r m x-r*tree.total q g m x|+
      |(r*m-(1-(1-r)^m))*(tree.total q g m x/m)| := abs_add_le _ _
    _ ≤ M*r^2*(m:ℝ)^2+r^2*(m:ℝ)^2*M := by
      rw [abs_mul,abs_of_nonneg hmass.1]
      exact add_le_add (tree.discountTrunc_total_error q g hr hr' hM hg m x)
        (mul_le_mul hmass.2 havg (abs_nonneg _) (by positivity))
    _ = _ := by ring

theorem discount_iterate_const (tree : TurnTree A) (q : A→X) (g : X→A→ℝ)
    (r h : ℝ) (n : ℕ) (x : X) :
    (tree.bellman g (fun x l => x+q l) r (1-r))^[n] (fun _ => h) x=
      tree.discountTrunc q g r n x+(1-r)^n*h := by
  induction n generalizing x with
  | zero => simp [discountTrunc,weightedValue]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have he : (tree.bellman g (fun x l => x+q l) r (1-r))^[n] (fun _ => h)=
        fun x => tree.discountTrunc q g r n x+(1-r)^n*h := funext ih
    rw [he,tree.bellman_add_const]
    change tree.discountTrunc q g r (n+1) x+(1-r)*((1-r)^n*h)=_
    rw [pow_succ]
    ring

theorem iterate_local_abs_sub_le [PseudoMetricSpace X] (tree : TurnTree A) (q : A→X)
    (g : X→A→ℝ) (a b : ℝ) (hb : 0≤b) {D : ℝ} (_hD₀ : 0≤D)
    (hD : ∀ x l, dist (x+q l) x≤D) {f h : X→ℝ} {C : ℝ}
    (n : ℕ) (x : X) (H : ∀ y, dist y x≤D*n → |f y-h y|≤C) :
    |(tree.bellman g (fun x l => x+q l) a b)^[n] f x-
      (tree.bellman g (fun x l => x+q l) a b)^[n] h x|≤b^n*C := by
  induction n generalizing x with
  | zero => simpa using H x (by simp)
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    unfold bellman
    apply tree.value_abs_sub_le
    intro l
    let B := tree.bellman g (fun x l => x+q l) a b
    change |a*g x l+b*(B^[n]) f (x+q l)-(a*g x l+b*(B^[n]) h (x+q l))| ≤ _
    rw [show a*g x l+b*(B^[n]) f (x+q l)-(a*g x l+b*(B^[n]) h (x+q l))=
      b*((B^[n]) f (x+q l)-(B^[n]) h (x+q l)) by ring,
      abs_mul,abs_of_nonneg hb,pow_succ]
    have hloc : ∀ y, dist y (x+q l)≤D*n → |f y-h y|≤C := by
      intro y hy
      apply H y
      push_cast
      linarith only [dist_triangle y (x+q l) x,hD x l,hy]
    exact (mul_le_mul_of_nonneg_left (ih (x+q l) hloc) hb).trans_eq (by ring)

theorem discountValue_blocks [PseudoMetricSpace X] (tree : TurnTree A) (q : A→X)
    (g : X→A→ℝ) {r M D : ℝ} (hr : 0<r) (hr' : r≤1) (hM : 0≤M) (hg : ∀ x l, |g x l|≤M)
    (hD₀ : 0≤D) (hD : ∀ x l, dist (x+q l) x≤D)
    {m : ℕ} (hm : 0<m) (k : ℕ) (h : ℝ) {ε : ℝ} (hε : 0≤ε) (x : X)
    (H : ∀ y, dist y x≤D*m*k → |tree.total q g m y/m-h|≤ε) :
    |tree.discountValue q g r x-h|≤ε+2*M*r^2*(m:ℝ)^2*k+(1-r)^(m*k)*(M+|h|) := by
  let V := tree.discountValue q g r
  let B := tree.bellman g (fun x l => x+q l) r (1-r)
  let E := 2*M*r^2*(m:ℝ)^2
  have hs : 0≤1-r := sub_nonneg.mpr hr'
  have hs' : (1-r)^m≤1 := pow_le_one₀ hs (by linarith)
  have hfix : B V=V := funext (fun x => tree.discountValue_fixed q g hr hr' hM hg x)
  have hiter (n : ℕ) : (B^[n]) V=V := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,hfix]
  induction k generalizing x with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,add_zero,pow_zero,one_mul]
    exact (abs_sub _ _).trans (by
      linarith only [tree.discountValue_bound q g hr hr' hM hg x,hε])
  | succ k ih =>
    have hsub (y : X) (hy : dist y x≤D*m) :
        |V y-h|≤ε+E*k+(1-r)^(m*k)*(M+|h|) := by
      apply ih y
      intro z hz
      apply H z
      push_cast
      linarith only [dist_triangle z y x,hy,hz]
    have hcmp : |(B^[m]) V x-(B^[m]) (fun _ => h) x|≤
        (1-r)^m*(ε+E*k+(1-r)^(m*k)*(M+|h|)) :=
      tree.iterate_local_abs_sub_le q g r (1-r) hs hD₀ hD m x hsub
    rw [hiter] at hcmp
    change |V x-(tree.bellman g (fun x l => x+q l) r (1-r))^[m] (fun _ => h) x|≤_ at hcmp
    rw [tree.discount_iterate_const] at hcmp
    have hloc := tree.discountTrunc_average_error q g hr.le hr' hM hg hm x
    have hh := H x (by simp; positivity)
    have hdiff : |tree.discountTrunc q g r m x-(1-(1-r)^m)*h|≤E+(1-(1-r)^m)*ε := by
      rw [show tree.discountTrunc q g r m x-(1-(1-r)^m)*h=
        (tree.discountTrunc q g r m x-(1-(1-r)^m)*(tree.total q g m x/m))+
          (1-(1-r)^m)*(tree.total q g m x/m-h) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hs')]
      exact add_le_add hloc (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hs'))
    have htri := abs_add_le (V x-(tree.discountTrunc q g r m x+(1-r)^m*h))
      (tree.discountTrunc q g r m x+(1-r)^m*h-h)
    rw [sub_add_sub_cancel] at htri
    have he : |tree.discountTrunc q g r m x+(1-r)^m*h-h|=
        |tree.discountTrunc q g r m x-(1-(1-r)^m)*h| := by congr 1; ring
    rw [he] at htri
    have hnon : 0≤E*k := by dsimp [E]; positivity
    have hsmall := mul_le_mul_of_nonneg_right hs' hnon
    change |V x-h|≤ε+E*(k+1:ℕ)+(1-r)^(m*(k+1))*(M+|h|)
    rw [Nat.mul_succ,pow_add,Nat.cast_succ]
    nlinarith only [htri,hcmp,hdiff,hsmall]

end TurnTree
end
end FiniteRange.Games
