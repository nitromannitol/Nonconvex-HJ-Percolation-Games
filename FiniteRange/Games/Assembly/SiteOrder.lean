import FiniteRange.Games.Criteria
import FiniteRange.Games.Comparison

/-! S4: a known site-dependent probability of Max moving first.
The fresh-order Bellman expectations are the actual convex combination
of the two observed-order values at the current site. -/
namespace FiniteRange.Games
noncomputable section
variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def mixedMatrix (r : ℝ) (f : I→J→ℝ) : ℝ :=
  r*matrixValue .maxFirst f+(1-r)*matrixValue .minFirst f

theorem mixedMatrix_bounds (r : ℝ) (hr : 0≤r) (hr' : r≤1)
    (f : I→J→ℝ) {a b : ℝ}
    (ha₁ : a≤matrixValue .maxFirst f) (ha₂ : a≤matrixValue .minFirst f)
    (hb₁ : matrixValue .maxFirst f≤b) (hb₂ : matrixValue .minFirst f≤b) :
    a≤mixedMatrix r f ∧ mixedMatrix r f≤b := by
  unfold mixedMatrix
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left ha₁ hr
    have h₂ := mul_le_mul_of_nonneg_left ha₂ (sub_nonneg.mpr hr')
    linarith
  · have h₁ := mul_le_mul_of_nonneg_left hb₁ hr
    have h₂ := mul_le_mul_of_nonneg_left hb₂ (sub_nonneg.mpr hr')
    linarith

namespace Game
variable (G : Game X I J)

def siteBellman (r : X→ℝ) (a b : ℝ) (f : X→ℝ) (x : X) : ℝ :=
  r x*G.bellman .maxFirst a b f x+(1-r x)*G.bellman .minFirst a b f x

def siteT (r : X→ℝ) (f : X→ℝ) := G.siteBellman r 1 1 f

def siteTotal (r : X→ℝ) : ℕ→X→ℝ
  | 0 => 0
  | n+1 => G.siteT r (siteTotal r n)

theorem siteBellman_mono (r : X→ℝ) (hr : ∀ x, 0≤r x) (hr' : ∀ x, r x≤1)
    (a b : ℝ) (hb : 0≤b) {f g : X→ℝ} (hfg : ∀ x, f x≤g x) (x : X) :
    G.siteBellman r a b f x≤G.siteBellman r a b g x := by
  unfold siteBellman
  have hm (rule : Rule) : G.bellman rule a b f x≤G.bellman rule a b g x := by
    unfold bellman
    apply matrixValue_mono
    intro i j
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hfg _) hb) _
  exact add_le_add (mul_le_mul_of_nonneg_left (hm .maxFirst) (hr x))
    (mul_le_mul_of_nonneg_left (hm .minFirst) (sub_nonneg.mpr (hr' x)))

theorem siteBellman_add_const (r : X→ℝ) (a b c : ℝ) (f : X→ℝ) (x : X) :
    G.siteBellman r a b (fun y => f y+c) x=G.siteBellman r a b f x+b*c := by
  unfold siteBellman bellman
  have he : (fun i j => a*G.reward x i j+b*(f (G.next x i j)+c))=
      (fun i j => (a*G.reward x i j+b*f (G.next x i j))+b*c) := by
    funext i j; ring
  rw [he,matrixValue_add_const,matrixValue_add_const]
  ring

theorem siteBellman_abs_sub_le (r : X→ℝ) (hr : ∀ x, 0≤r x) (hr' : ∀ x, r x≤1)
    (a b : ℝ) (hb : 0≤b) {f g : X→ℝ} {C : ℝ} (x : X)
    (h : ∀ i j, |f (G.next x i j)-g (G.next x i j)|≤C) :
    |G.siteBellman r a b f x-G.siteBellman r a b g x|≤b*C := by
  have h₁ := G.bellman_abs_sub_le .maxFirst a b hb x h
  have h₂ := G.bellman_abs_sub_le .minFirst a b hb x h
  unfold siteBellman
  rw [show r x*G.bellman .maxFirst a b f x+(1-r x)*G.bellman .minFirst a b f x-
    (r x*G.bellman .maxFirst a b g x+(1-r x)*G.bellman .minFirst a b g x)=
    r x*(G.bellman .maxFirst a b f x-G.bellman .maxFirst a b g x)+
    (1-r x)*(G.bellman .minFirst a b f x-G.bellman .minFirst a b g x) by ring]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ r x*(b*C)+(1-r x)*(b*C) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (hr x),abs_of_nonneg (sub_nonneg.mpr (hr' x))]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (hr x))
        (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr (hr' x)))
    _ = _ := by ring

theorem siteTotal_age (r : X→ℝ) (hr : ∀ x, 0≤r x) (hr' : ∀ x, r x≤1)
    {M : ℝ} (_hM : 0≤M) (hpay : ∀ x i j, |G.reward x i j|≤M)
    (n : ℕ) (x : X) :
    |G.siteTotal r (n+1) x-G.siteTotal r n x|≤M := by
  induction n generalizing x with
  | zero =>
    have h₁ : |G.total .maxFirst 1 x|≤M := by simpa using G.total_bound .maxFirst hpay 1 x
    have h₂ : |G.total .minFirst 1 x|≤M := by simpa using G.total_bound .minFirst hpay 1 x
    change |r x*G.total .maxFirst 1 x+(1-r x)*G.total .minFirst 1 x-0|≤M
    rw [sub_zero]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ r x*M+(1-r x)*M := by
        rw [abs_mul,abs_mul,abs_of_nonneg (hr x),abs_of_nonneg (sub_nonneg.mpr (hr' x))]
        exact add_le_add (mul_le_mul_of_nonneg_left h₁ (hr x))
          (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr (hr' x)))
      _ = _ := by ring
  | succ n ih =>
    change |G.siteBellman r 1 1 (G.siteTotal r (n+1)) x-
      G.siteBellman r 1 1 (G.siteTotal r n) x|≤M
    simpa only [one_mul] using G.siteBellman_abs_sub_le r hr hr' 1 1 zero_le_one x
      (fun i j => ih (G.next x i j))

end Game

variable [AddCommGroup X]

theorem separated_mixed_symbol (u v : X) (p : X→+ℝ) (r : ℝ) :
    mixedMatrix r (fun i j => -p (separatedMoves u v i j))=|p u|-|p v| := by
  unfold mixedMatrix
  rw [separated_symbol u v p .maxFirst,separated_symbol u v p .minFirst]
  ring

theorem separated_site_pair_bounds (u v : X) (g : X→Bool→Bool→ℝ)
    (r : X→ℝ) (hr : ∀ x, 0≤r x) (hr' : ∀ x, r x≤1) {M : ℝ}
    (hg : ∀ x i j, |g x i j|≤M) (i j : Bool) (f : X→ℝ) (x : X) :
    min (-M+f (x-separatedMoves u v i j))
      (g x (!i) j+f (x+separatedMoves u v (!i) j))≤
      (latticeGame (separatedMoves u v) g).siteT r f x ∧
    (latticeGame (separatedMoves u v) g).siteT r f x≤
      max (M+f (x+separatedMoves u v i j)) (g x (!i) j+f (x+separatedMoves u v (!i) j)) := by
  obtain ⟨h₁,h₂⟩ := separated_pair_bounds u v g .maxFirst hg i j f x
  obtain ⟨h₃,h₄⟩ := separated_pair_bounds u v g .minFirst hg i j f x
  unfold Game.siteT Game.siteBellman
  constructor
  · have ha := mul_le_mul_of_nonneg_left h₁ (hr x)
    have hb := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr (hr' x))
    unfold Game.T at ha hb
    linarith
  · have ha := mul_le_mul_of_nonneg_left h₂ (hr x)
    have hb := mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr (hr' x))
    unfold Game.T at ha hb
    linarith

end
end FiniteRange.Games
