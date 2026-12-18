import FiniteRange.Games.Assembly.HullRingScale

/-! H9: fixed annulus mesh and exterior time-window algebra. The
integer ring parameter can be chosen as the square w^2. All constants
are fixed before the observation horizon. -/
open Filter
namespace FiniteRange.Games
noncomputable section

theorem boundary_cutoff_budget {A J w u α : ℝ}
    (hα : 0<α) (hw : 0≤w) (hu : 0≤u)
    (hmesh : (A+1)*J/α≤w) :
    (A+1)*J*(w*u)≤α*(w^2*u) := by
  have hh := (div_le_iff₀ hα).mp hmesh
  have hh' := mul_le_mul_of_nonneg_right hh (mul_nonneg hw hu)
  nlinarith only [hh']

theorem boundary_inner_cutoff {A δ J s Bcut shift : ℝ}
    (hA : 2≤A) (_hδ : 0<δ) (hδ' : δ≤1/8) (hs : 0<s) (hJ : 1≤J)
    (hshift : A*shift≤δ*s/4) (hcut : (A+1)*J*s≤Bcut) :
    s≤Bcut ∧ A*(s+shift)+δ*s/2≤Bcut := by
  have hAj := mul_le_mul_of_nonneg_right hJ (show 0≤A+1 by linarith only [hA])
  have hAj' := mul_le_mul_of_nonneg_right hAj hs.le
  have hAs := mul_le_mul_of_nonneg_right hA hs.le
  have hds := mul_le_mul_of_nonneg_right hδ' hs.le
  constructor
  · nlinarith only [hAs,hAj',hcut,hs]
  · nlinarith only [hshift,hAj',hcut,hds,hs]

/-- Taking w large preserves the mesh scale, and then taking u large
makes the integer test ages fit. -/
theorem boundary_mesh_large {D A J Cshift α δ b c : ℝ}
    (hD : 1≤D) (_hA : 2≤A) (hJ : 1≤J) (_hC : 0≤Cshift)
    (hα : 0<α) (hδ : 0<δ) (hbc : b<c) :
    ∀ᶠ w : ℝ in atTop, 2≤w ∧
      (2*Cshift+64*D+2)*J≤(w:ℝ) ∧ 2*J≤(w:ℝ) ∧
      2*Cshift≤(w:ℝ)^2 ∧ b+1/(w:ℝ)^2≤(b+c)/2 ∧
      (A+1)*J/α≤(w:ℝ) ∧ 8/δ≤(w:ℝ) ∧
      ∀ᶠ u : ℝ in atTop, 1≤u ∧ 64*D≤((w:ℝ)*u)/J ∧
        2≤(w:ℝ)*u ∧ (A+1)*J*((w:ℝ)*u)≤α*((w:ℝ)^2*u) ∧
        u≤δ*((w:ℝ)*u)/8 := by
  filter_upwards [eventually_gt_atTop (max 2 (max ((2*Cshift+64*D+2)*J)
    (max (2*J) (max (2*Cshift) (max (2/(c-b))
    (max ((A+1)*J/α) (8/δ)))))))] with w hw
  have bound (x : ℝ) (hx : x≤max 2 (max ((2*Cshift+64*D+2)*J)
      (max (2*J) (max (2*Cshift) (max (2/(c-b)) (max ((A+1)*J/α) (8/δ))))))) :
      x≤(w:ℝ) := hx.trans hw.le
  have hw₂ : (2:ℝ)≤w := bound _ (le_max_left _ _)
  have hwpos : 0 < w := by linarith only [hw₂]
  have hw₁' : 1≤(w:ℝ) := by linarith only [hw₂]
  have hmesh₁ := bound _ ((le_max_left _ _).trans (le_max_right _ _))
  have hmesh₂ := bound _ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hmesh₃ := bound _ ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hmesh₄ := bound _ ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have hmesh₅ := bound _ ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))
  have hmesh₆ := bound _ ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))
  have hsquare : (w:ℝ)≤(w:ℝ)^2 := by nlinarith only [hw₁',mul_nonneg (sub_nonneg.mpr hw₁') (show 0≤(w:ℝ) by linarith only [hw₂])]
  refine ⟨hw₂,hmesh₁,hmesh₂,hmesh₃.trans hsquare,?_,hmesh₅,hmesh₆,?_⟩
  · have hh := (div_le_iff₀ (sub_pos.mpr hbc)).mp hmesh₄
    have hh' := mul_le_mul_of_nonneg_right hsquare (sub_nonneg.mpr hbc.le)
    have hgap : 1/(w:ℝ)^2≤(c-b)/2 := by
      apply (div_le_iff₀ (show 0<(w:ℝ)^2 by positivity)).mpr
      nlinarith only [hh,hh']
    linarith only [hgap]
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (64*D*J)] with u hu hu'
  have hD0 : 0≤D := zero_le_one.trans hD
  have hwu := mul_le_mul_of_nonneg_right hw₁' (zero_le_one.trans hu)
  refine ⟨hu,?_,?_,boundary_cutoff_budget hα (by positivity) (zero_le_one.trans hu) hmesh₅,?_⟩
  · apply (le_div_iff₀ (zero_lt_one.trans_le hJ)).mpr
    nlinarith only [hu',hwu]
  · have hh := mul_le_mul_of_nonneg_right hw₂ (zero_le_one.trans hu)
    nlinarith only [hh,hu]
  · have hh := (div_le_iff₀ hδ).mp hmesh₆
    have hh' := mul_le_mul_of_nonneg_right hh (zero_le_one.trans hu)
    nlinarith only [hh']

/-- The exterior lower test window from the paper. It uses only the
lower bound on R and a bound on the vertex distance from the origin. -/
theorem boundary_outer_window {N L R w a τ C r₀ : ℝ}
    (hN : 0<N) (_hL : 0≤L) (hw : 0<w) (ha : 0<a) (hτ : 0<τ) (_hC : 0≤C)
    (hR : N*Real.exp (-L)≤R)
    (hvertex : r₀≤C*N*Real.exp (L/2))
    (hlarge₁ : 2*w≤τ*a*Real.exp L)
    (hlarge₂ : 4*C*w≤τ*a*Real.exp (3*L/2))
    (hlarge₃ : 4≤τ*Real.exp (3*L)) :
    N*Real.exp (-2*L)≤τ*(a*(R/w))/2 ∧
      ∀ l, a*(R/w)≤l → r₀+l≤Real.exp (3*L)*(τ*l/2) := by
  have hexp₁ : Real.exp L*Real.exp (-2*L)=Real.exp (-L) := by rw [← Real.exp_add]; congr 1; ring
  have hexp₂ : Real.exp (3*L/2)*Real.exp (L/2)=Real.exp (2*L) := by rw [← Real.exp_add]; congr 1; ring
  have hexp₃ : Real.exp (3*L)*Real.exp (-L)=Real.exp (2*L) := by rw [← Real.exp_add]; congr 1; ring
  have h₁ := mul_le_mul_of_nonneg_right hlarge₁
    (show 0≤N*Real.exp (-2*L) by positivity)
  have h₁' : 2*w*(N*Real.exp (-2*L))≤τ*a*(N*Real.exp (-L)) := by
    calc
      _ ≤ _ := h₁
      _ = _ := by rw [show τ*a*Real.exp L*(N*Real.exp (-2*L))=τ*a*N*(Real.exp L*Real.exp (-2*L)) by ring,hexp₁]; ring
  have h₂ := mul_le_mul_of_nonneg_left hR (show 0≤τ*a by positivity)
  have hT : N*Real.exp (-2*L)≤τ*(a*(R/w))/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have hh := (le_div_iff₀ hw).mpr (show (N*Real.exp (-2*L)*2)*w≤τ*a*R by nlinarith only [h₁',h₂])
    convert hh using 1; ring
  refine ⟨hT,fun l hl => ?_⟩
  have h₂' := mul_le_mul_of_nonneg_right hlarge₂ (show 0≤N*Real.exp (L/2) by positivity)
  have hR' := mul_le_mul_of_nonneg_left hR (show 0≤τ*a*Real.exp (3*L) by positivity)
  have hvertex' := mul_le_mul_of_nonneg_right hvertex (show 0≤4*w by positivity)
  have hh : 4*w*r₀≤τ*a*Real.exp (3*L)*R := by
    calc
      _ ≤ 4*C*w*(N*Real.exp (L/2)) := by nlinarith only [hvertex']
      _ ≤ τ*a*Real.exp (3*L)*(N*Real.exp (-L)) := by
        calc
          _ ≤ _ := h₂'
          _ = _ := by
            rw [show τ*a*Real.exp (3*L/2)*(N*Real.exp (L/2))=τ*a*N*(Real.exp (3*L/2)*Real.exp (L/2)) by ring,
              show τ*a*Real.exp (3*L)*(N*Real.exp (-L))=τ*a*N*(Real.exp (3*L)*Real.exp (-L)) by ring,
              hexp₂,hexp₃]
      _ ≤ _ := hR'
  have hl' := mul_le_mul_of_nonneg_left hl (show 0≤τ*Real.exp (3*L) by positivity)
  have hR₀ : 4*r₀≤τ*Real.exp (3*L)*l := by
    have hh' := (le_div_iff₀ hw).mpr (show 4*r₀*w≤τ*Real.exp (3*L)*a*R by nlinarith only [hh])
    have heq : τ*Real.exp (3*L)*a*R/w=τ*Real.exp (3*L)*(a*(R/w)) := by ring
    rw [heq] at hh'
    exact hh'.trans hl'
  have hR0 : 0≤R := (by positivity : 0≤N*Real.exp (-L)).trans hR
  have hl0 : 0≤l := (by positivity : 0≤a*(R/w)).trans hl
  have hcost := mul_le_mul_of_nonneg_right hlarge₃ hl0
  nlinarith only [hR₀,hcost]

end
end FiniteRange.Games
