import FiniteRange.Games.Assembly.BoundaryHull
import FiniteRange.Games.Assembly.DiscreteBoundarySign
import FiniteRange.Games.Assembly.LineContactIteration
import FiniteRange.Games.Assembly.RadialVertex

/-! H9 and H11. Actual radial contacts with a one-turn dual comparison
on a fixed ball yield both local finite-age tests and a whole ball of
high tilted averages. -/
open scoped RealInnerProductSpace
namespace FiniteRange.Games
noncomputable section
variable {X I J : Type*} [PseudoMetricSpace X]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

structure RadialContact (G : Game X I J) (rule : Rule) (ell W : X→ℝ)
    (y : X) (c radius C e : ℝ) : Prop where
  zero : W y=0
  nonneg : ∀ x, 0≤W x
  height : ∀ x, dist x y≤radius → W x≤C*(dist x y+e)
  drift : ∀ x, dist x y≤radius →
    G.S rule (fun z => ell z+W z) x≤ell x+W x-c

namespace RadialContact
variable {G : Game X I J} {rule : Rule} {ell W : X→ℝ}
  {y : X} {c radius C e D : ℝ}

theorem iterate (H : RadialContact G rule ell W y c radius C e) (hD : 0≤D)
    (hmove : ∀ x i j, dist (G.next x i j) x≤D)
    (x : X) (t : ℕ) (hfit : dist x y+D*t≤radius) :
    (G.S rule)^[t] (fun z => ell z+W z) x≤ell x+W x-c*t := by
  apply G.contact_iterate_ball rule hD hmove (fun z => ell z+W z) t x
  intro z hz
  apply H.drift
  linarith only [dist_triangle z x y,hz,hfit]

theorem lower (H : RadialContact G rule ell W y c radius C e) (hD : 0≤D)
    (hmove : ∀ x i j, dist (G.next x i j) x≤D)
    (x : X) {t : ℕ} (ht : 0<t) (hfit : dist x y+D*t≤radius) :
    c-C*(dist x y+e)/(t:ℝ)≤(G.tilt ell).average rule t x := by
  have hheight := H.height x (by linarith only [hfit,mul_nonneg hD (Nat.cast_nonneg (α:=ℝ) t)])
  have hh := G.radial_contact_ball_lower rule ell W hmove H.nonneg ht x (H.iterate hD hmove x t hfit)
  exact (sub_le_sub_left (div_le_div_of_nonneg_right hheight (Nat.cast_nonneg _)) c).trans hh

/-- A contact gives a strictly high ball at a fraction of its original
observation age. The height loss is divided by that positive age. -/
theorem high_ball {N α w gap : ℝ} (H : RadialContact G rule ell W y c (α*N) C e)
    (hD : 1≤D) (hC : 0≤C) (_hα : 0<α) (_hN : 0≤N) (_hw : 0<w) (hw' : w≤1)
    (hgap : 0<gap) (hmove : ∀ x i j, dist (G.next x i j) x≤D)
    {t : ℕ} (ht : 0<t) (htime : D*t≤α*N/4)
    (hwidth : 2*C*w≤gap/4) (herr : C*e≤gap*(t:ℝ)/4) :
    ∀ x, dist x y≤2*(w*t) → c-gap<(G.tilt ell).average rule t x := by
  intro x hx
  have ht0 : 0<(t:ℝ) := by exact_mod_cast ht
  have hfit : dist x y+D*t≤α*N := by
    have h₁ := mul_le_mul_of_nonneg_right hw' ht0.le
    have h₂ := mul_le_mul_of_nonneg_right hD ht0.le
    linarith only [hx,h₁,h₂,htime]
  have hh := H.lower (zero_le_one.trans hD) hmove x ht hfit
  have hW : C*(dist x y+e)/(t:ℝ)≤gap/2 := by
    apply (div_le_iff₀ ht0).mpr
    have h₁ := mul_le_mul_of_nonneg_left hx hC
    have h₂ := mul_le_mul_of_nonneg_right hwidth ht0.le
    nlinarith only [h₁,h₂,herr]
  linarith only [hh,hW,hgap]

end RadialContact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial alternative supplies exactly the local contact used
in H9's already checked H7 and support comparison. -/
theorem RadialContact.to_boundary {G : Game X I J} {rule : Rule}
    {pos : X→E} {p : E} {W : X→ℝ} {y : X} {c radius C e D cutoff : ℝ}
    (H : RadialContact G rule (fun x => ⟪p,pos x⟫) W y c radius C e)
    (hD : 0≤D) (hfit : (1+D)*cutoff≤radius)
    (hmove : ∀ x i j, dist (G.next x i j) x≤D) :
    BoundaryContact G rule pos p y W c cutoff := by
  refine ⟨H.zero,H.nonneg,fun x t hx _ _ ht => ?_⟩
  apply H.iterate hD hmove
  have hh := mul_le_mul_of_nonneg_left ht hD
  nlinarith only [hx,hh,hfit]

/- The unshifted vertex supplies the inner ball of the H9 barrier.
Its relative size is fixed before the large observation. -/
omit [InnerProductSpace ℝ E] in
theorem radial_contact_inner_radius {C δ : ℝ} (hC : 0≤C) (hδ : 0<δ) :
    ∃ a : ℝ, 0<a ∧ ∀ (G : Game X I J) (rule : Rule) (pos : X→E)
      (_hdist : ∀ x y, dist x y=‖pos x-pos y‖) (ell W : X→ℝ) (y : X)
      {c radius e s : ℝ}, RadialContact G rule ell W y c radius C e →
      0<s → s≤radius → C*e≤δ*s/8 →
      ∀ x, ‖pos x-pos y‖<a*s → ‖pos x-pos y‖≤s ∧ W x<δ*s/4 := by
  obtain ⟨a,ha,hnear⟩ := radial_vertex_without_shift (E:=E) (X:=X) hC hδ
  refine ⟨a,ha,?_⟩
  intro G rule pos hdist ell W y c radius e s H hs hR he
  exact hnear pos (pos y) W hs hR he (fun x hx => by
    have hh := H.height x (by rwa [hdist])
    rw [hdist] at hh
    linarith only [hh])

end
end FiniteRange.Games
