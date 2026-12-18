import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! L8–L9 choose deterministic line scales after the finite slope list.
Equivalent to taking j large: choose a small fixed σ, put r=floor(σR),
then choose γ and τ₀ smaller than the two resulting lower radii/ages.
The additive √R term is negligible uniformly within the inner and
exterior scales. -/
open Filter Topology
namespace FiniteRange.Games
noncomputable section

/-- An integer floor is at least half its argument once the argument is
at least two. -/
theorem floor_half {x : ℝ} (h : 2≤x) : x/2≤(⌊x⌋₊:ℝ) ∧ (⌊x⌋₊:ℝ)≤x :=
  ⟨by linarith [Nat.lt_floor_add_one x],Nat.floor_le (by linarith)⟩

/-- The shell radius grows proportionally to R, whereas max(1,√R) is
small relative to it. This is the needed scale lemma for either L8 or L9. -/
theorem choose_line_radius {σ e T : ℝ} (hσ : 0<σ) (he : 0<e) (_hT : 0≤T) :
    ∀ᶠ R : ℝ in atTop, ∃ r : ℕ, σ*R/2≤(r:ℝ) ∧ (r:ℝ)≤σ*R ∧ T≤(r:ℝ) ∧
      max 1 (Real.sqrt R)≤e*(r:ℝ) := by
  let B := max 1 (max (2/σ) (max (2*T/σ) (max (2/(e*σ)) ((2/(e*σ))^2))))
  filter_upwards [eventually_ge_atTop B] with R hR
  have h1 : 1≤R := (le_max_left _ _).trans hR
  have h2 : 2/σ≤R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have h3 : 2*T/σ≤R := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hR))
  have h4 : 2/(e*σ)≤R := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hR)))
  have h5 : (2/(e*σ))^2≤R := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hR)))
  have hsize : 2≤σ*R := by have h := (div_le_iff₀ hσ).mp h2; linarith
  let r := ⌊σ*R⌋₊
  obtain ⟨hlo,hhi⟩ := floor_half hsize
  have hT' := (div_le_iff₀ hσ).mp h3
  have heσ : 0<e*σ := mul_pos he hσ
  have hOne := (div_le_iff₀ heσ).mp h4
  have hsR : 0≤R := by linarith
  have hs : 2/(e*σ)≤Real.sqrt R := by
    rw [← Real.sqrt_sq (by positivity : 0≤2/(e*σ))]
    exact Real.sqrt_le_sqrt h5
  have hh := (div_le_iff₀ heσ).mp hs
  have hsq := Real.sq_sqrt hsR
  have hmul := mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg R)
  have hsqrt : Real.sqrt R≤e*(σ*R/2) := by
    rw [show Real.sqrt R*(e*σ)*Real.sqrt R=e*σ*(Real.sqrt R)^2 by ring,hsq] at hmul
    linarith only [hmul]
  refine ⟨r,hlo,hhi,by linarith,?_⟩
  exact max_le (by linarith only [hOne,mul_le_mul_of_nonneg_left hlo he.le])
    (hsqrt.trans (mul_le_mul_of_nonneg_left hlo he.le))

private theorem line_budgets {A B C D l R t F : ℝ}
    (hA : 2≤A) (hB : 0≤B) (hC : 1≤C) (hD : 1≤D)
    (hR : 1≤R) (hl : 0<l) (ht : 0≤t) (hDt : D*t≤l/32)
    (hsize : (A+B+C+2)*l≤R/8) (hF : C*F≤R/4) :
    (A+1)*l+B*t<R ∧ C*(l+D*t+F)<R := by
  have htl : t≤l := by linarith only [hl,hDt,mul_le_mul_of_nonneg_right hD ht]
  have hCl := mul_le_mul_of_nonneg_right hC hl.le
  constructor
  · linarith only [hsize,hR,hCl,hl,mul_le_mul_of_nonneg_left htl hB]
  · linarith only [hsize,hR,hF,hl,hCl,mul_le_mul_of_nonneg_right hA hl.le,
      mul_nonneg hB hl.le,mul_le_mul_of_nonneg_left hDt (zero_le_one.trans hC)]

/-- For each fixed list factor J and drift constants, one can choose all
relative scales before R. Every annular H7 test and exterior support
step then satisfies the L8 outside-test ages. The budget inequalities
ensure that both the all-sites height cap and the fixed-order plan cap
are below R. -/
theorem choose_line_scales {D A B C M δ k₁ J ω k : ℝ}
    (hD : 1≤D) (hA : 2≤A) (hB : 0≤B) (hC : 1≤C) (hM : 0≤M)
    (hδ : 0<δ) (hJ : 1≤J) (hω : 0<ω) (_hk : 1≤k) :
    ∃ a τ γ τ₀ σ : ℝ, 0<a ∧ a≤1 ∧ a≤δ/(4*C) ∧ 0<τ ∧ D*τ≤1/4 ∧ (M+|k₁|)*τ≤δ ∧
      0<γ ∧ 0<τ₀ ∧ 0<σ ∧
      ∀ᶠ R : ℝ in atTop, ∃ r : ℕ, 0<(r:ℝ) ∧ σ*R/2≤(r:ℝ) ∧ (r:ℝ)≤σ*R ∧
        64*D≤(r:ℝ)/J ∧ k+D≤(r:ℝ) ∧ 2*k≤a*r ∧ 2≤τ*(a*r) ∧
        max 1 (Real.sqrt R)≤δ*r/(4*C) ∧ C*max 1 (Real.sqrt R)≤R/4 ∧ B*(r:ℝ)≤R/8 ∧
        (∀ l : ℝ, (r:ℝ)/J≤l → l≤J*r →
          let t := ⌊l/(32*D)⌋₊
          γ*R≤l ∧ τ₀*l≤(t:ℝ) ∧ D*t≤l/4 ∧ l+D*t≤ω*R ∧
          (A+1)*l+B*t<R ∧ C*(l+D*t+max 1 (Real.sqrt R))<R) ∧
        ∀ l : ℝ, a*r≤l → γ*R≤l ∧ τ₀*l≤(⌊τ*l⌋₊:ℝ) ∧ D*(⌊τ*l⌋₊:ℝ)≤l/4 := by
  have hD0 : 0<D := by linarith
  have hC0 : 0<C := by linarith
  have hJ0 : 0<J := by linarith
  let a := min (1/2) (δ/(4*C))
  let τ := min (1/(8*D)) (δ/(2*(M+|k₁|+1)))
  let σ := min (ω/(4*J)) (1/(8*J*(A+B+C+2)))
  let β := 1/(32*D)
  let τ₀ := min (β/2) (τ/2)
  let γ := min (σ/(2*J)) (a*σ/2)
  have ha : 0<a := by dsimp [a]; positivity
  have ha' : a≤1 := (min_le_left _ _).trans (by norm_num)
  have hτ : 0<τ := by dsimp [τ]; positivity
  have hσ : 0<σ := by dsimp [σ]; positivity
  have hβ : 0<β := by dsimp [β]; positivity
  have hτD : D*τ≤1/4 := by
    have hh := mul_le_mul_of_nonneg_left (min_le_left (1/(8*D)) (δ/(2*(M+|k₁|+1)))) hD0.le
    change D*τ≤_ at hh
    have he : D*(1/(8*D))=1/8 := by field_simp
    linarith
  have hτshort : (M+|k₁|)*τ≤δ := by
    have hh := mul_le_mul_of_nonneg_left (min_le_right (1/(8*D)) (δ/(2*(M+|k₁|+1))))
      (show 0≤M+|k₁|+1 by positivity)
    have he : (M+|k₁|+1)*(δ/(2*(M+|k₁|+1)))=δ/2 := by field_simp
    rw [he] at hh
    change (M+|k₁|+1)*τ≤_ at hh
    linarith only [hh,hτ,hδ]
  refine ⟨a,τ,γ,τ₀,σ,ha,ha',(min_le_right _ _),hτ,hτD,hτshort,by dsimp [γ]; positivity,
    by dsimp [τ₀]; positivity,hσ,?_⟩
  let T := max (64*D*J) (max (k+D) (max (2*k/a) (2/(τ*a))))
  let e := min (δ/(4*C)) (1/(4*C*σ))
  have hT : 0≤T := by unfold T; positivity
  have he : 0<e := by unfold e; positivity
  filter_upwards [choose_line_radius hσ he hT,eventually_ge_atTop (1:ℝ)] with R hR hR1
  obtain ⟨r,hrlo,hrhi,hrT,hsmall⟩ := hR
  have hr0 : 0<(r:ℝ) := (by positivity : 0<σ*R/2).trans_le hrlo
  have hrJ : 64*D≤(r:ℝ)/J := (le_div_iff₀ hJ0).mpr ((le_max_left _ _).trans hrT)
  have hrk : k+D≤(r:ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hrT)
  have hra : 2*k≤a*r := by
    have hh := (div_le_iff₀ ha).mp ((le_max_left (2*k/a) (2/(τ*a))).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hrT)))
    linarith
  have hrt : 2≤τ*(a*r) := by
    have hh := (div_le_iff₀ (mul_pos hτ ha)).mp ((le_max_right (2*k/a) (2/(τ*a))).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hrT)))
    linarith only [hh]
  have heδ : max 1 (Real.sqrt R)≤δ*r/(4*C) := by
    have hh := mul_le_mul_of_nonneg_right (min_le_left (δ/(4*C)) (1/(4*C*σ))) hr0.le
    exact hsmall.trans (by rw [← div_mul_eq_mul_div]; exact hh)
  have heR : C*max 1 (Real.sqrt R)≤R/4 := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right (δ/(4*C)) (1/(4*C*σ))) hr0.le
    have hE := hsmall.trans hh
    have hrR := mul_le_mul_of_nonneg_left hrhi (show 0≤1/(4*C*σ) by positivity)
    have heq : 1/(4*C*σ)*(σ*R)=R/(4*C) := by field_simp
    rw [heq] at hrR
    change max 1 (Real.sqrt R)≤1/(4*C*σ)*r at hE
    have hbound := hE.trans hrR
    linarith only [(le_div_iff₀ (by positivity : 0<4*C)).mp hbound]
  have hσJ : 2*J*σ≤ω := by
    have hh := mul_le_mul_of_nonneg_left (min_le_left (ω/(4*J)) (1/(8*J*(A+B+C+2))))
      (show 0≤2*J by positivity)
    have heq : 2*J*(ω/(4*J))=ω/2 := by field_simp; norm_num
    rw [heq] at hh
    change 2*J*σ≤_ at hh
    linarith
  have hσbudget : J*(A+B+C+2)*σ≤1/8 := by
    have hh := mul_le_mul_of_nonneg_left (min_le_right (ω/(4*J)) (1/(8*J*(A+B+C+2))))
      (show 0≤J*(A+B+C+2) by positivity)
    have heq : J*(A+B+C+2)*(1/(8*J*(A+B+C+2)))=1/8 := by field_simp
    rw [heq] at hh
    exact hh
  have hBr : B*(r:ℝ)≤R/8 := by
    have hh := mul_le_mul_of_nonneg_left hrhi hB
    have hcoef : B≤J*(A+B+C+2) := by
      have h := mul_le_mul_of_nonneg_right hJ (show 0≤A+B+C+2 by positivity)
      linarith
    have hbudget := mul_le_mul_of_nonneg_right hσbudget (show 0≤R by linarith)
    linarith only [hh,hbudget,mul_le_mul_of_nonneg_right hcoef (show 0≤σ*R by positivity)]
  refine ⟨r,hr0,hrlo,hrhi,hrJ,hrk,hra,hrt,heδ,heR,hBr,?_,?_⟩
  · intro l hl hlo
    let t := ⌊l/(32*D)⌋₊
    have hl0 : 0<l := (by positivity : 0<(r:ℝ)/J).trans_le hl
    have htime : 2≤l/(32*D) := (le_div_iff₀ (by positivity : 0<32*D)).mpr (by linarith)
    obtain ⟨htlo,hthi⟩ := floor_half htime
    have htlo' : β*l/2≤(t:ℝ) := by dsimp [β,t]; simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using htlo
    have hDtime : D*(t:ℝ)≤l/32 := by
      have hh := mul_le_mul_of_nonneg_left hthi hD0.le
      have heq : D*(l/(32*D))=l/32 := by field_simp
      exact hh.trans_eq heq
    have hγl : γ*R≤l := by
      have hh := mul_le_mul_of_nonneg_right (min_le_left (σ/(2*J)) (a*σ/2)) (show 0≤R by linarith)
      apply hh.trans
      apply le_trans _ hl
      exact (le_div_iff₀ hJ0).mpr (by rw [show σ/(2*J)*R*J=σ*R/2 by field_simp]; exact hrlo : σ/(2*J)*R*J≤r)
    have ht0 : τ₀*l≤(t:ℝ) := (mul_le_mul_of_nonneg_right (min_le_left (β/2) (τ/2)) hl0.le).trans (by linarith only [htlo'])
    have hll : l≤J*σ*R := hlo.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrhi hJ0.le)
    have hbudget : (A+B+C+2)*l≤R/8 := by
      have hh := mul_le_mul_of_nonneg_left hll (show 0≤A+B+C+2 by positivity)
      linarith only [hh,mul_le_mul_of_nonneg_right hσbudget (zero_le_one.trans hR1)]
    have hb := line_budgets hA hB hC hD hR1 hl0 (by positivity) hDtime hbudget heR
    refine ⟨hγl,ht0,by linarith only [hDtime,hl0],?_,hb⟩
    linarith only [hll,hl0,hDtime,mul_le_mul_of_nonneg_right hσJ (zero_le_one.trans hR1)]
  intro l hl
  have hl0 : 0<l := (mul_pos ha hr0).trans_le hl
  have htime : 2≤τ*l := hrt.trans (mul_le_mul_of_nonneg_left hl hτ.le)
  obtain ⟨htlo,hthi⟩ := floor_half htime
  have hγl : γ*R≤l := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right (σ/(2*J)) (a*σ/2)) (show 0≤R by linarith)
    exact hh.trans ((by linarith only [mul_le_mul_of_nonneg_left hrlo ha.le] : a*σ/2*R≤a*r).trans hl)
  exact ⟨hγl,(mul_le_mul_of_nonneg_right (min_le_right _ _) hl0.le).trans (by simpa [mul_comm,div_eq_mul_inv,mul_assoc,mul_left_comm] using htlo),
    (mul_le_mul_of_nonneg_left hthi hD0.le).trans (by linarith only [mul_le_mul_of_nonneg_right hτD hl0.le])⟩

end
end FiniteRange.Games
