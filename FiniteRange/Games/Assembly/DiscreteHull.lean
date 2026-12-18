import FiniteRange.Games.RecordContact
import FiniteRange.Shared.Hull

/-! Discrete H7. Slope variables are relative to p as in the translated
slope-body construction. The state space is embedded isometrically in
its Euclidean span, so the lemma also covers the one-dimensional side
test. The geometric band and the integer age estimates are separate from
the actual game comparison. -/
open Set Metric FiniteRange.Shared
open scoped RealInnerProductSpace
namespace FiniteRange.Games
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def DiscreteBand (s J : ℝ) (i : ℕ) (z : E) : Prop :=
  2^i*s ≤ J*‖z‖ ∧ 2^i*‖z‖ ≤ J*s

omit [InnerProductSpace ℝ E] in
theorem DiscreteBand.mono {s J : ℝ} {i j : ℕ} {z : E}
    (h : DiscreteBand s J j z) (hs : 0 < s) (hij : i ≤ j) :
    DiscreteBand s J i z :=
  ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hij) hs.le).trans h.1,
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hij) (norm_nonneg _)).trans h.2⟩

omit [InnerProductSpace ℝ E] in
theorem DiscreteBand.expand {s J : ℝ} {i : ℕ} {z v : E}
    (h : DiscreteBand s J (i+1) z) (hJ : 0 < J)
    (hv : ‖v-z‖ ≤ ‖z‖/8) : DiscreteBand s J i v := by
  have hlo : ‖z‖ ≤ 2*‖v‖ := by
    have htriangle := norm_add_le (z-v) v
    rw [sub_add_cancel,norm_sub_rev z v] at htriangle
    linarith [norm_nonneg z]
  have hhi : ‖v‖ ≤ 2*‖z‖ := by
    linarith [norm_le_norm_sub_add v z,norm_nonneg z]
  obtain ⟨h₁,h₂⟩ := h
  rw [pow_succ] at h₁ h₂
  constructor
  · linarith only [h₁,mul_le_mul_of_nonneg_left hlo hJ.le]
  · linarith only [h₂,mul_le_mul_of_nonneg_left hhi (show (0:ℝ) ≤ 2^i by positivity)]

/-- The integer age used in the paper fits inside one eighth of the
current radius and gains at least 4δ times that radius. -/
theorem hull_age {D r b c δ : ℝ} (hD : 0 < D) (hr : 64*D ≤ r)
    (hbc : b < c) (hδ : 4*δ ≤ (c-b)/(128*D)) :
    D*(⌊r/(32*D)⌋₊:ℝ) ≤ r/8 ∧
    4*δ*r ≤ (c-b)/2*(⌊r/(32*D)⌋₊:ℝ) := by
  have hr0 : 0 ≤ r := (by positivity : 0 ≤ 64*D).trans hr
  have ht : (⌊r/(32*D)⌋₊:ℝ) ≤ r/(32*D) :=
    Nat.floor_le (div_nonneg hr0 (by positivity))
  have ht' := Nat.lt_floor_add_one (r/(32*D))
  have h₂ : 2 ≤ r/(32*D) := (le_div_iff₀ (by positivity : 0 < 32*D)).mpr (by linarith)
  have hlow : r/(64*D) ≤ (⌊r/(32*D)⌋₊:ℝ) := by
    have he : r/(64*D) = (r/(32*D))/2 := by ring
    rw [he]
    linarith
  constructor
  · have h := mul_le_mul_of_nonneg_left ht hD.le
    calc
      _ ≤ D*(r/(32*D)) := h
      _ = r/32 := by field_simp
      _ ≤ _ := by linarith
  · calc
      _ ≤ (c-b)/(128*D)*r := mul_le_mul_of_nonneg_right hδ hr0
      _ = (c-b)/2*(r/(64*D)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by linarith)

namespace Game

variable {X I J : Type*} [PseudoMetricSpace X]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- H7's nested annulus argument. The side predicate is arbitrary as
long as the short local comparison ball stays on that side; take it
identically true for the full-dimensional case. -/
theorem discrete_hull_margin (G : Game X I J) (rule : Rule)
    (pos : X → E) (hmetric : ∀ x y, dist x y = ‖pos x-pos y‖)
    (center : E) (p : E) (W : X → ℝ)
    {D A s J₀ b c δ : ℝ} {n : ℕ} {q : ℕ → E} {L : Set E}
    (hD : 0 < D) (hmove : ∀ x i j, dist (G.next x i j) x ≤ D)
    (_hA : 2 ≤ A) (hs : 0 < s) (hJ : 0 < J₀)
    (hsize : 64*D ≤ s/J₀) (hbc : b < c) (hδ : 0 < δ) (hδ' : δ ≤ 1/8)
    (hgap : 4*δ ≤ (c-b)/(128*D))
    (hlist : SlopeList L (0:E) δ A q n) (hq : ∀ i ≤ n, ‖q i‖ ≤ A)
    (hW : ∀ x, 0 ≤ W x)
    (ball : X → ℕ → Finset X)
    (hball : ∀ x k y, y ∈ ball x k ↔ dist y x ≤ D*k)
    (side : X → Prop)
    (hside : ∀ x y, side x → dist y x ≤ ‖pos x-center‖/8 → side y)
    (hcontact : ∀ x, side x → DiscreteBand s J₀ 0 (pos x-center) →
      W x ≤ (A+1)*‖pos x-center‖ →
      (G.S rule)^[⌊‖pos x-center‖/(32*D)⌋₊] (fun x => ⟪p,pos x⟫+W x) x ≤
        ⟪p,pos x⟫+W x-c*(⌊‖pos x-center‖/(32*D)⌋₊:ℝ))
    (hlow : ∀ x, side x → DiscreteBand s J₀ 0 (pos x-center) →
      ∀ i ≤ n, (G.tilt (fun x => ⟪p+q i,pos x⟫)).total rule
        ⌊‖pos x-center‖/(32*D)⌋₊ x ≤ (b+c)/2*(⌊‖pos x-center‖/(32*D)⌋₊:ℝ)) :
    ∀ x, side x → DiscreteBand s J₀ (n+1) (pos x-center) →
      ∀ r ∈ slopeBody (slopeHull q n) δ A,
        ⟪r,pos x-center⟫+2*δ*‖pos x-center‖ ≤ W x := by
  have hmargin : ∀ i ≤ n, ∀ x, side x → DiscreteBand s J₀ (i+1) (pos x-center) →
      ⟪q i,pos x-center⟫+4*δ*‖pos x-center‖ ≤ W x := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi x hx hz
      have houter := hz.mono hs (Nat.zero_le _)
      have hrad : s/J₀ ≤ ‖pos x-center‖ := by
        apply (div_le_iff₀ hJ).mpr
        have hh := houter.1
        rw [pow_zero,one_mul,mul_comm J₀] at hh
        exact hh
      let k := ⌊‖pos x-center‖/(32*D)⌋₊
      obtain ⟨hk,hgain⟩ := hull_age hD (hsize.trans hrad) hbc hgap
      change D*(k:ℝ) ≤ ‖pos x-center‖/8 at hk
      change 4*δ*‖pos x-center‖ ≤ (c-b)/2*(k:ℝ) at hgain
      by_cases hsmall : W x ≤ (A+1)*‖pos x-center‖
      · have hctr := hcontact x hx houter hsmall
        have hlo := hlow x hx houter i hi
        obtain ⟨y,hy,hstep⟩ := G.contact_plane_descent rule hD.le hmove
          (fun z => ⟪p+q i,pos z⟫) (fun z => ⟪p,pos z⟫+W z)
          k x b c hctr hlo (ball x k) (hball x k)
        have hnear : dist y x ≤ ‖pos x-center‖/8 := hy.trans hk
        have hySide := hside x y hx hnear
        rw [hmetric] at hnear
        have hnorm : ‖(pos y-center)-(pos x-center)‖ ≤ ‖pos x-center‖/8 := by
          simpa only [sub_sub_sub_cancel_right] using hnear
        have hyBand := hz.expand hJ hnorm
        have hprev : ⟪q i,pos y-center⟫ ≤ W y := by
          cases i with
          | zero => simpa [hlist.start] using hW y
          | succ j =>
            apply hlist.next_margin hδ hi
            intro l hl
            exact ih l (by omega) (by omega) y hySide (hyBand.mono hs (by omega))
        simp only [inner_add_left] at hstep
        rw [inner_sub_right] at hprev
        rw [inner_sub_right]
        linarith only [hprev,hstep,hgain]
      · have hq' := (real_inner_le_norm (q i) (pos x-center)).trans
          (mul_le_mul_of_nonneg_right (hq i hi) (norm_nonneg _))
        linarith [mul_le_mul_of_nonneg_right (show 4*δ ≤ 1 by linarith) (norm_nonneg (pos x-center))]
  intro x hx hz r hr
  exact body_margin hδ (q := q) (z := pos x-center)
    (fun i hi => hmargin i hi x hx (hz.mono hs (by omega))) hr

end Game
end
end FiniteRange.Games
