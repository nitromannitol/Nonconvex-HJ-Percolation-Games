import FiniteRange.Games.Assembly.BoundaryHull
import FiniteRange.Games.Assembly.DiscreteBoundarySign
import FiniteRange.Games.Assembly.OrderShift

/-! H9. Radial rounding and escape tests give a cap for the terminal
body's low slopes. The escape test charges the omitted inner ball. -/
open Set Metric FiniteRange.Shared
open scoped RealInnerProductSpace
namespace FiniteRange.Games
noncomputable section
variable {E X I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [PseudoMetricSpace X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem boundary_radial_cap (pos : X→E) (hdist : ∀ x y, dist x y=‖pos x-pos y‖)
    (z : X) (W : X→ℝ) {K : Set E} {A C Cw B E₀ δ s H : ℝ}
    (hA : 0≤A) (hC : 0≤C) (hCw : 0≤Cw) (hB : 0≤B) (hE : 0≤E₀) (hδ : 0≤δ)
    (hs : 0<s) (hH : 2≤H) (hBR : B≤s/2)
    (hbudget : ((A+Cw)*B+Cw*E₀)/s≤C-Cw)
    (hb : ∀ r∈K, ‖r‖≤A)
    (hcover : ∀ v : E, ∃ x, ‖pos x-v‖≤B)
    (hW : ∀ x, dist x z≤2*s → W x≤Cw*(dist x z+E₀))
    (hhull : ∀ x, s/H≤dist x z → dist x z≤H*s →
      ∀ r∈K, ⟪r,pos x-pos z⟫+2*δ*dist x z≤W x) :
    ∀ r∈K, ‖r‖≤C := by
  intro r hr
  by_cases hz0 : r=0
  · simpa [hz0] using hC
  have hn : 0<‖r‖ := norm_pos_iff.mpr hz0
  let v := (s/‖r‖) • r
  have hv : ‖v‖=s := by
    dsimp [v]
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg hs.le hn.le),div_mul_cancel₀ _ hn.ne']
  obtain ⟨x,hx⟩ := hcover (pos z+v)
  have hx' : ‖(pos x-pos z)-v‖≤B := by
    rw [show (pos x-pos z)-v=pos x-(pos z+v) by abel]
    exact hx
  have hdist' : s-B≤dist x z ∧ dist x z≤s+B := by
    have h₁ := norm_add_le ((pos x-pos z)-v) v
    rw [sub_add_cancel,hv] at h₁
    have h₂ := norm_add_le (v-(pos x-pos z)) (pos x-pos z)
    rw [sub_add_cancel,hv,norm_sub_rev v (pos x-pos z)] at h₂
    rw [hdist]
    exact ⟨by linarith only [h₂,hx'],by linarith only [h₁,hx']⟩
  have hsmall : s/H≤dist x z := by
    apply (div_le_iff₀ (show 0<H by linarith only [hH])).mpr
    have hh : s/2≤dist x z := by linarith only [hdist'.1,hBR]
    have hh' := mul_le_mul_of_nonneg_left hH (dist_nonneg (x:=x) (y:=z))
    linarith only [hh,hh']
  have hlarge : dist x z≤2*s := by linarith only [hdist'.2,hBR,hs]
  have hh := hhull x hsmall (hlarge.trans (mul_le_mul_of_nonneg_right hH hs.le)) r hr
  have hh' : ⟪r,pos x-pos z⟫≤W x := by linarith only [hh,mul_nonneg (by positivity : 0≤2*δ) (dist_nonneg (x:=x) (y:=z))]
  have hWx := hW x hlarge
  rw [hdist] at hWx
  have hcap := radial_hull_cap hs hA hCw hB hE (hb r hr) hx' hh' hWx
  linarith only [hcap,hbudget]

/-- A deterministic escape estimate: a low member with large radius
would have upper threshold at least c', contradicting the escape cap. -/
theorem boundary_escape_cap (G : Game X I J) (rule : Rule) (pos : X→E)
    (hdist : ∀ x y, dist x y=‖pos x-pos y‖) (p : E) (x₀ z : X) (W : X→ℝ)
    (U V : E→ℝ) (Low : Set E) {K : Set E}
    {A D C c c' ξ δ s H cutoff T₀ Kext : ℝ}
    (hA : 0≤A) (hD : 1≤D) (hδ : 0≤δ) (hs : 2≤s) (hH : 0<H) (hHD : D≤H)
    (hmove : ∀ x i j, dist (G.next x i j) x≤D)
    (hb : ∀ r∈K, ‖r‖≤A) (hcut : s≤cutoff)
    (hcontact : BoundaryContact G rule pos p z W c cutoff)
    (hhull : ∀ x, s/H≤dist x z → dist x z≤H*s →
      ∀ r∈K, ⟪r,pos x-pos z⟫+2*δ*dist x z≤W x)
    (hgap : c'+ξ<c-2*A/H)
    (hT₀ : T₀≤(⌊s⌋₊:ℝ)) (hfit : dist z x₀≤Kext*(⌊s⌋₊:ℝ))
    (hgood : BoundaryExteriorGood G rule pos U V p x₀ A ξ T₀ Kext)
    (hcap : ∀ q∈Low, c'≤U q → ‖q-p‖≤C) :
    ∀ r∈K, p+r∈Low → ‖r‖≤C := by
  intro r hr hl
  let t := ⌊s⌋₊
  have ht : 0<t := by
    have hh : 1≤t := Nat.le_floor (by rw [Nat.cast_one]; linarith only [hs])
    omega
  have hts : (t:ℝ)≤s := Nat.floor_le (by linarith only [hs])
  have hctr := hcontact.2.2 z t (by simp; linarith only [hs,hcut])
    (by rw [hcontact.1]; linarith only [hs,hcut]) ht (hts.trans hcut)
  let ell := fun x => ⟪p,pos x-pos z⟫
  have heq : (fun x => ell x+W x) = (fun x => (⟪p,pos x⟫+W x)+(-⟪p,pos z⟫)) := by
    funext x
    simp only [ell,inner_sub_right]
    ring
  have hcontact' : (G.S rule)^[t] (fun x => ⟪p,pos x-pos z⟫+W x) z≤-c*t := by
    change (G.S rule)^[t] (fun x => ell x+W x) z≤_
    rw [heq,G.S_iterate_add_const]
    rw [hcontact.1] at hctr
    linarith only [hctr]
  have hmean := G.hull_escape_test rule pos hdist p r W z (zero_le_one.trans hD) hH hs hA
    (hb r hr) hcontact.2.1 hmove (by
      intro x hx₁ hx₂
      rw [← hdist] at hx₁ hx₂
      have hh := hhull x hx₁ (hx₂.trans (mul_le_mul_of_nonneg_right hHD (by linarith only [hs]))) r hr
      linarith only [hh,mul_nonneg (by positivity : 0≤2*δ) (dist_nonneg (x:=x) (y:=z))])
    hcontact'
  have hupper := (hgood (p+r) z t (by simpa using hb r hr) ht hT₀ hfit).2
  have hh : c'≤U (p+r) := by linarith only [hmean,hupper,hgap]
  simpa using hcap (p+r) hl hh

end
end FiniteRange.Games
