import FiniteRange.Games.Assembly.BoundaryScale
import FiniteRange.Games.Assembly.RingRate

/-! H9 escape contact scales. The record height budget is linear in
R, and the smaller record age floor(R/(4D)) lies below the first
maximizer's available horizon. -/
open Filter Real Set
namespace FiniteRange.Games
noncomputable section

structure EscapeScaleSpec (D B B₁ η ζ α j N L R : ℝ) : Prop where
  pos : 0<R
  lower : 1≤R/j
  large : 8*D≤R
  upper : R≤N
  error : B≤R/(2*j)
  firstAge : B₁*(⌊R/(4*D)⌋₊:ℝ)≤η*N/2
  ringAge : B*(⌈R/j⌉₊:ℝ)≤ζ/(16*D)*R
  cutoff : α*R+B*(α*R)≤ζ/(16*D)*R
  window : N*exp (-2*L)≤R
  siteWindow : (D+2)*N≤exp (3*L)*R

theorem choose_escape_scales {D B B₁ η ζ gap : ℝ}
    (hD : 1≤D) (hB : 0≤B) (hB₁ : 0≤B₁) (hη : 0<η) (hζ : 0<ζ) (hgap : 0<gap) :
    ∃ α>0, ∀ᶠ j : ℝ in atTop, 2≤j ∧ 1/j<gap ∧
      ∃ L₀≥0, ∀ᶠ N : ℕ in atTop, ∀ L≥L₀, L≤log N/4 →
        0<N ∧ (D+1)*N≤2*(N*exp (L/2)) ∧
        ∀ R∈Icc (N*exp (-L)) (N*exp (-L/2)),
          EscapeScaleSpec D B B₁ η ζ α j N L R := by
  have hd : 0<D := zero_lt_one.trans_le hD
  let β := ζ/(16*D)
  have hβ : 0<β := by dsimp [β]; positivity
  let α := β/(2*(B+1))
  have hα : 0<α := by dsimp [α]; positivity
  refine ⟨α,hα,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (2/gap),eventually_ge_atTop (2*B/β)] with j hj hjgap hjbudget
  have hj0 : 0<j := by linarith only [hj]
  have hjgap' := (div_le_iff₀ hgap).mp hjgap
  have hjbudget' := (div_le_iff₀ hβ).mp hjbudget
  have hgap' : 1/j<gap := (div_lt_iff₀ hj0).mpr (by linarith only [hjgap'])
  let K := max (D+2) (B₁/(2*D*η)+1)
  have hK : 1≤K := (by linarith only [hD] : 1≤D+2).trans (le_max_left _ _)
  have hK0 : 0<K := zero_lt_one.trans_le hK
  let L₀ := 2*log K
  have hL₀ : 0≤L₀ := mul_nonneg (by norm_num) (log_nonneg hK)
  refine ⟨hj,hgap',L₀,hL₀,?_⟩
  let R₀ := max (8*D) (max j (2*j*B))
  have htop : Tendsto (fun N : ℕ => exp (3/4*log N)) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<3/4)).mpr
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_gt_atTop (0:ℕ),htop.eventually (eventually_ge_atTop R₀)] with N hN hlarge L hL hL'
  have hN0 : 0<(N:ℝ) := by exact_mod_cast hN
  have hL0 : 0≤L := hL₀.trans hL
  have hKexp : K≤exp (L/2) := by
    rw [← exp_log hK0,exp_le_exp]
    dsimp [L₀] at hL
    linarith only [hL]
  have hDexp := (le_max_left (D+2) (B₁/(2*D*η)+1)).trans hKexp
  have hcenter : (D+1)*(N:ℝ)≤2*((N:ℝ)*exp (L/2)) := by
    have hh := mul_le_mul_of_nonneg_right hDexp hN0.le
    have he := mul_nonneg hN0.le (exp_pos (L/2)).le
    nlinarith only [hh,he,hN0]
  refine ⟨hN,hcenter,fun R hR => ?_⟩
  have hRpos : 0<R := (by positivity : 0<(N:ℝ)*exp (-L)).trans_le hR.1
  have hRlarge : R₀≤R := hlarge.trans (by
    rw [← log_le_log_iff (exp_pos _) hRpos,log_exp]
    have hh := log_le_log (by positivity : 0<(N:ℝ)*exp (-L)) hR.1
    rw [log_mul hN0.ne' (exp_pos _).ne',log_exp] at hh
    linarith only [hh,hL'])
  have hR8 := (le_max_left (8*D) _).trans hRlarge
  have hRj := (le_max_left j (2*j*B)).trans ((le_max_right (8*D) _).trans hRlarge)
  have hRB := (le_max_right j (2*j*B)).trans ((le_max_right (8*D) _).trans hRlarge)
  have hu : 1≤R/j := (le_div_iff₀ hj0).mpr (by simpa only [one_mul] using hRj)
  have herror : B≤R/(2*j) := (le_div_iff₀ (by positivity : 0<2*j)).mpr (by linarith only [hRB])
  have hRupper : R≤N := hR.2.trans (by
    have hh : exp (-L/2)≤1 := by rw [← exp_zero,exp_le_exp]; linarith only [hL0]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hN0.le)
  have hBexp : B₁≤2*D*η*exp (L/2) := by
    have hh := (le_max_right (D+2) (B₁/(2*D*η)+1)).trans hKexp
    have hh' : B₁/(2*D*η)≤exp (L/2) := by linarith only [hh]
    have he := (div_le_iff₀ (by positivity : 0<2*D*η)).mp hh'
    linarith only [he]
  have hRE : R*exp (L/2)≤N := by
    have hh := mul_le_mul_of_nonneg_right hR.2 (exp_pos (L/2)).le
    have he : (N:ℝ)*exp (-L/2)*exp (L/2)=N := by
      rw [mul_assoc,← exp_add,show -L/2+L/2=0 by ring,exp_zero,mul_one]
    exact hh.trans_eq he
  have hfirst : B₁*(⌊R/(4*D)⌋₊:ℝ)≤η*N/2 := by
    have hfloor := Nat.floor_le (by positivity : 0≤R/(4*D))
    have h₁ := mul_le_mul_of_nonneg_right hBexp hRpos.le
    have h₂ := mul_le_mul_of_nonneg_left hRE (show 0≤2*D*η by positivity)
    have hh : B₁*(R/(4*D))≤η*N/2 := by
      rw [show B₁*(R/(4*D))=B₁*R/(4*D) by ring,div_le_iff₀ (by positivity : 0<4*D)]
      nlinarith only [h₁,h₂]
    exact (mul_le_mul_of_nonneg_left hfloor hB₁).trans hh
  have hring : B*(⌈R/j⌉₊:ℝ)≤β*R := by
    have hceil := (Nat.ceil_lt_add_one (by positivity : 0≤R/j)).le
    have hT : (⌈R/j⌉₊:ℝ)≤2*(R/j) := by linarith only [hceil,hu]
    have hh : B*(2*(R/j))≤β*R := by
      rw [show B*(2*(R/j))=2*B*R/j by ring,div_le_iff₀ hj0]
      nlinarith only [mul_le_mul_of_nonneg_right hjbudget' hRpos.le]
    exact (mul_le_mul_of_nonneg_left hT hB).trans hh
  have hcutoff : α*R+B*(α*R)≤β*R := by
    have he : α+B*α=β/2 := by dsimp [α]; field_simp; ring
    have hh := mul_le_mul_of_nonneg_right (show α+B*α≤β by linarith only [he,hβ]) hRpos.le
    nlinarith only [hh]
  have hwindow : N*exp (-2*L)≤R := (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [hL0] : -2*L≤ -L)) hN0.le).trans hR.1
  have hsite : (D+2)*(N:ℝ)≤exp (3*L)*R := by
    calc
      _ ≤ (N:ℝ)*exp (L/2) := by linarith only [mul_le_mul_of_nonneg_right hDexp hN0.le]
      _ ≤ (N:ℝ)*exp (2*L) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hL0])) hN0.le
      _ = exp (3*L)*((N:ℝ)*exp (-L)) := by
        rw [show exp (3*L)*((N:ℝ)*exp (-L))=(N:ℝ)*(exp (3*L)*exp (-L)) by ring,
          ← exp_add,show 3*L+ -L=2*L by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left hR.1 (exp_pos _).le
  exact ⟨hRpos,hu,hR8,hRupper,herror,hfirst,hring,hcutoff,hwindow,hsite⟩

end
end FiniteRange.Games
