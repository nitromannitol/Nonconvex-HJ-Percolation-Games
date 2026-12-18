import FiniteRange.Games.Assembly.LineFixedExterior
import FiniteRange.Games.Assembly.FairCorrectorCase
import FiniteRange.Games.Assembly.FairZeroCase

/-! L8/L9 uniform fair-order exterior contradiction. The auxiliary event
is either two-sided ordered heights, the zero displacement pair at
cutoff one, or the steep corrector with the concentrated growth bound.
All constants in the exterior test are chosen before the reward vector
field and before R. -/
open Set Filter Topology FiniteRange.Shared
namespace FiniteRange.Games
noncomputable section

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Auxiliary deterministic contact event for the fair game. In the
positive symmetric-displacement case the corrector is provided by the
one-sided finite-range excess-sum estimate. -/
def FairLineAux (q : I→J→ℤ) (g : ℤ→I→J→ℝ) (W : ℤ→ℝ)
    (D : ℕ) (k : ℤ) (C C' R window E₀ c k₁ : ℝ) : Prop :=
  (latticeGame q g).IsLineContact .fair D c R 0
    (fun x z => k≤z-x ∨ k≤x-z) (fun x z => C*|((z-x:ℤ):ℝ)|) W ∨
  (k=1 ∧ maxFirstMove q=0 ∧ minFirstMove q=0) ∨
  ∃ Φ : ℤ→ℝ, StrictAnti Φ ∧ Φ (k+(D:ℤ))=C*((k:ℝ)+(D:ℝ))+1 ∧
    (∀ x : ℤ, -(2*window)≤(x:ℝ) → x≤k+(D:ℤ) → Φ x≤C'*(|(x:ℝ)|+E₀)) ∧
    ((∃ b', b'<c ∧ ∀ x, Φ x-b'≤(latticeGame q g).S .fair Φ x) ∨
      (∀ x, (latticeGame q g).S .fair Φ x≤Φ x-k₁))

private theorem both_heights {D : ℕ} {k : ℤ} (hk : 1≤k)
    {C C₀ window R E₀ c : ℝ} (hC : 0≤C) (hC₀ : 1≤C₀)
    (hC₀C : C≤C₀) (hC₀k : 4*C*(k:ℝ)≤C₀)
    (hsize : 2*(D:ℝ)+2*(k:ℝ)≤window) (hfit : 2*window+(k:ℝ)+(D:ℝ)≤R)
    (hE : 1≤E₀) (hdist : ∀ x y : ℤ, dist x y=|((y-x:ℤ):ℝ)|)
    (G : Game ℤ I J) (W : ℤ→ℝ)
    (hboth : G.IsLineContact .fair D c R 0
      (fun x z => k≤z-x ∨ k≤x-z) (fun x z => C*|((z-x:ℤ):ℝ)|) W) :
    ∀ x : ℤ, |(x:ℝ)|≤window → W x≤C₀*(|(x:ℝ)|+E₀) := by
  have hk' : 1≤(k:ℝ) := by exact_mod_cast hk
  have hD : 0≤(D:ℝ) := by positivity
  have hd0 (x : ℤ) : dist x 0=|(x:ℝ)| := by rw [hdist,zero_sub,Int.cast_neg,abs_neg]
  have horder (x z : ℤ) (hx : |(x:ℝ)|≤R+D) (hz : |(z:ℝ)|≤R+D)
      (h : k≤z-x ∨ k≤x-z) := hboth.2.2.1 x z (by simpa [hd0] using hx) (by simpa [hd0] using hz) h
  have hfar (x : ℤ) (hx : |(x:ℝ)|≤R+D) (h : (k:ℝ)≤|(x:ℝ)|) : W x≤C*|(x:ℝ)| := by
    have h' : k≤x ∨ k≤ -x := by
      by_cases hx0 : 0≤x
      · rw [abs_of_nonneg (by exact_mod_cast hx0)] at h
        exact Or.inl (by exact_mod_cast h)
      · rw [abs_of_nonpos (by exact_mod_cast (le_of_not_ge hx0))] at h
        exact Or.inr (by exact_mod_cast h)
    have hh := horder 0 x (by simp; linarith) hx (by simpa using h')
    simpa [hboth.1,zero_sub,sub_zero] using hh
  have hrad (x : ℤ) (hx : |(x:ℝ)|≤window) : W x≤C₀*(|(x:ℝ)|+E₀) := by
    by_cases h : (k:ℝ)≤|(x:ℝ)|
    · have hh := hfar x (by linarith) h
      linarith only [hh,mul_le_mul_of_nonneg_right hC₀C (abs_nonneg (x:ℝ)),mul_nonneg (show 0≤C₀ by linarith) (show 0≤E₀ by linarith)]
    · let z := x+2*k
      have hxlo : -(k:ℝ)<x := by linarith [neg_le_abs (x:ℝ)]
      have hxhi : (x:ℝ)<k := by linarith [le_abs_self (x:ℝ)]
      have hz' : (z:ℝ)=(x:ℝ)+2*(k:ℝ) := by dsimp [z]; push_cast; ring
      have hz0 : 0≤(z:ℝ) := by linarith
      have hza : |(z:ℝ)|≤R+D := by
        rw [abs_of_nonneg hz0,hz']
        linarith [hsize,hfit]
      have hh := hfar z hza (by rw [abs_of_nonneg hz0,hz']; linarith)
      have hdiff := horder z x hza (by linarith) (Or.inr (by dsimp [z]; omega))
      have he : |((x-z:ℤ):ℝ)|=2*(k:ℝ) := by dsimp [z]; rw [show x-(x+2*k)= -(2*k) by omega]; push_cast; rw [abs_of_nonpos (by linarith)]; ring
      change W x - W z ≤ C*|((x-z:ℤ):ℝ)| at hdiff
      rw [he] at hdiff
      rw [abs_of_nonneg hz0,hz'] at hh
      have hbound : W x≤C*|(x:ℝ)|+4*C*(k:ℝ) := by linarith only [hh,hdiff,mul_le_mul_of_nonneg_left (le_abs_self (x:ℝ)) hC]
      have he' : 1≤E₀ := hE
      exact hbound.trans (by linarith only [hC₀k,mul_le_mul_of_nonneg_right hC₀C (abs_nonneg (x:ℝ)),mul_le_mul_of_nonneg_left he' (show 0≤C₀ by linarith)])
  exact hrad

/-- The fair analogue of the fixed-order exterior incompatibility. The
window fraction ω is fixed for the corrector estimate, independently of
the sample. It is also used for the zero-pair excessive-bond search. -/
theorem fair_line_exterior (h : ℝ→ℝ) {D : ℕ} (hD : 1≤D) {k : ℤ} (hk : 1≤k)
    {C C' M u k₁ k₂ b c : ℝ} (hC : 0≤C) (hC' : 0≤C') (hM : 0≤M)
    (h₀ : h 0≤b) (hu : u<k₁) (h₁₂ : k₁<k₂) (h₂b : k₂<b) (hbc : b<c)
    (hdist : ∀ x y : ℤ, dist x y=|((y-x:ℤ):ℝ)|) :
    ∃ ω A ξ γ τ₀ : ℝ, 0<ω ∧ 0<A ∧ 0<ξ ∧ 0<γ ∧ 0<τ₀ ∧
      ∀ᶠ R : ℝ in atTop, ∀ (q : I→J→ℤ) (g : ℤ→I→J→ℝ),
        (∀ i j, |q i j|≤(D:ℤ)) → (∀ x i j, |g x i j|≤M) →
        ∀ W : ℤ→ℝ, (latticeGame q g).IsLineContact .fair D c R 0
          (fun x z => k≤z-x) (fun x z => C*((z-x:ℤ):ℝ)) W →
        FairLineAux q g W D k C C' R (ω*R) (max 1 (Real.sqrt R)) c k₁ →
        LineExteriorGood (latticeGame q g) .fair h D A ξ γ τ₀ R →
        (∃ᶠ t : ℕ in atTop, (latticeGame q g).average .fair t k<u) → False := by
  let B := 2*M+3*C*(D:ℝ)+1
  let Csum := C'+C'*(2*(D:ℝ)+2*(k:ℝ))+C*(2*(D:ℝ)+3*(k:ℝ))
  let C₀ := max 1 (max C (max C' (max B (max (4*C*(k:ℝ)) Csum))))
  let C₁ := 2*C₀+1
  let A := C₁+1
  let δ := min (1/8) ((c-b)/(512*(D:ℝ)))
  let ξ := min ((c-b)/4) ((b-k₂)/2)
  let ω := min (1/8) (1/(8*(B+C'+1)))
  have hD0 : 0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have hD' : 1≤(D:ℝ) := by exact_mod_cast hD
  have hk' : 1≤(k:ℝ) := by exact_mod_cast hk
  have hB : 0≤B := by dsimp [B]; positivity
  have hCsum : 0≤Csum := by dsimp [Csum]; positivity
  have hC₀ : 1≤C₀ := le_max_left _ _
  have hC₀C : C≤C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₀C' : C'≤C₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC₀B : B≤C₀ := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hC₀k : 4*C*(k:ℝ)≤C₀ := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hC₀sum : Csum≤C₀ := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hC₁ : 1≤C₁ := by dsimp [C₁]; linarith
  have hA : 2≤A := by dsimp [A]; linarith
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδ' : δ≤1/8 := min_le_left _ _
  have hgap : 4*δ≤(c-b)/(128*(D:ℝ)) := by
    have hh := mul_le_mul_of_nonneg_left (min_le_right (1/8) ((c-b)/(512*(D:ℝ)))) (by norm_num : (0:ℝ)≤4)
    change 4*δ≤_ at hh
    calc
      _ ≤ _ := hh
      _ = _ := by ring
  have hξ : 0<ξ := by unfold ξ; positivity
  have hξ₁ : ξ≤(c-b)/2 := (min_le_left _ _).trans (by linarith)
  have hξ₂ : k₂+ξ≤b := by have hh := min_le_right ((c-b)/4) ((b-k₂)/2); change ξ≤_ at hh; linarith
  have hω : 0<ω := by dsimp [ω]; positivity
  have hω' : ω≤1/8 := min_le_left _ _
  have hωcost : (B+C'+1)*ω≤1/8 := by
    have hh := mul_le_mul_of_nonneg_left (min_le_right (1/8) (1/(8*(B+C'+1))))
      (show 0≤B+C'+1 by positivity)
    change (B+C'+1)*ω≤_ at hh
    exact hh.trans_eq (by field_simp)
  obtain ⟨n,Q,qm,qp,hlist,hterminal,hq,hqm,hqp,hm,hm',hp,hp'⟩ :=
    line_terminal_body h 0 b C₁ δ hC₁ hδ hδ' h₀
  let J₀ := (2:ℝ)^(n+1)*2
  have hJ : 1≤J₀ := by dsimp [J₀]; linarith only [one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n := n+1)]
  obtain ⟨a,τ,γ,τ₀,σ,ha,ha',ha'',hτ,hτD,hshort,hγ,hτ₀,hσ,hscales⟩ :=
    choose_line_scales hD' hA hB hC₀ hM hδ hJ hω hk' (k₁ := k₁)
  refine ⟨ω,A,ξ,γ,τ₀,hω,by linarith,hξ,hγ,hτ₀,?_⟩
  filter_upwards [hscales,eventually_ge_atTop (4*(k:ℝ)*J₀/σ),eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((2*(D:ℝ)+2*(k:ℝ))/ω),
    eventually_gt_atTop (4*(C'+1)*((k:ℝ)+(D:ℝ)+1))] with R hR hRk hR0 hRlarge hRlarge' q g hmove hpay W hcontact haux hgood hlow
  let G := latticeGame q g
  let E₀ := max 1 (Real.sqrt R)
  let window := ω*R
  obtain ⟨r,hr,hrlo,hrhi,hrJ,hrk,hra,hrt,hE,hER,hBr,hann,houter⟩ := hR
  have hrr : 0<r := by exact_mod_cast hr
  have hAnnR := hann (r:ℝ) (div_le_self hr.le hJ) (le_mul_of_one_le_left hr.le hJ)
  have hrw : (r:ℝ)≤window := by
    have hh := hAnnR.2.2.2.1
    have ht : 0≤(D:ℝ)*(⌊(r:ℝ)/(32*(D:ℝ))⌋₊:ℝ) := by positivity
    exact (le_add_of_nonneg_right ht).trans hh
  have hwR : window≤R := by dsimp [window]; linarith only [hR0,mul_le_mul_of_nonneg_right hω' (show 0≤R by linarith)]
  have hAr : (A+1)*(r:ℝ)<R := by
    have hh := hAnnR.2.2.2.2.1
    linarith only [hh,mul_nonneg hB (show 0≤(⌊(r:ℝ)/(32*(D:ℝ))⌋₊:ℝ) by positivity)]
  have hscale : ∀ l : ℝ, (r:ℝ)/J₀≤l → l≤J₀*(r:ℝ) →
      let t := ⌊l/(32*(D:ℝ))⌋₊
      (D:ℝ)*t≤l/4 ∧ l+(D:ℝ)*t≤window ∧ C₀*(l+(D:ℝ)*t+E₀)<R := by
    intro l h₁ h₂
    obtain ⟨_,_,hD,hfit,_,hW⟩ := hann l h₁ h₂
    exact ⟨hD,hfit,hW⟩
  have hkr' : 2*(k:ℝ)≤(r:ℝ)/J₀ := by
    apply (le_div_iff₀ (zero_lt_one.trans_le hJ)).mpr
    linarith only [hrlo,(div_le_iff₀ hσ).mp hRk]
  have hsize : 2*(D:ℝ)+2*(k:ℝ)≤window := by
    have hh := (div_le_iff₀ hω).mp hRlarge
    dsimp [window]
    linarith only [hh]
  have hfit : 2*window+(k:ℝ)+(D:ℝ)≤R := by
    dsimp [window]
    linarith only [hRlarge',hR0,mul_le_mul_of_nonneg_right hω' (show 0≤R by linarith only [hR0]),
      mul_nonneg hC' (show 0≤(k:ℝ)+(D:ℝ)+1 by positivity)]
  have hΦfit : C'*(2*window+(k:ℝ)+(D:ℝ)+E₀)<R := by
    have hωC : C'*ω≤1/8 := by linarith only [hωcost,mul_nonneg (show 0≤B+1 by positivity) hω.le]
    have hwC := mul_le_mul_of_nonneg_right hωC (show 0≤R by linarith only [hR0])
    have hEC : C'*E₀≤R/4 := (mul_le_mul_of_nonneg_right hC₀C' (by dsimp [E₀]; positivity)).trans hER
    dsimp [window]
    linarith only [hwC,hEC,hRlarge',hk',hD',hC',hR0]
  have hcut : B*window<R := by
    have hωB : B*ω≤1/8 := by linarith only [hωcost,mul_nonneg (show 0≤C'+1 by positivity) hω.le]
    dsimp [window]
    linarith only [hR0,mul_le_mul_of_nonneg_right hωB (show 0≤R by linarith only [hR0])]
  have hcg : k₁≤c := h₁₂.le.trans (h₂b.le.trans hbc.le)
  have hmove' : ∀ x i j, dist (G.next x i j) x≤D := by
    intro x i j
    change dist (x+q i j) x≤D
    rw [hdist,show x-(x+q i j)= -(q i j) by omega,Int.cast_neg,abs_neg]
    exact_mod_cast hmove i j
  have hCase : Nonempty (LineContactCase G .fair D A r J₀ C₀ E₀ c k₁ k) := by
    rcases haux with hboth | hzero | ⟨Φ,hmono,hanchor,hΦbound,hcorrect⟩
    · have hd0 (x : ℤ) : dist x 0=|(x:ℝ)| := by rw [hdist,zero_sub,Int.cast_neg,abs_neg]
      have hrad := both_heights hk hC hC₀ hC₀C hC₀k hsize hfit
        (show 1≤E₀ from le_max_left _ _) hdist G W hboth
      exact G.ball_contact_case .fair W univ true hD0 (by linarith) (by linarith) hk hkr' hr hrw hwR hAr hcg
        hdist hmove' hboth.2.1 (fun _ _ => mem_univ _) (fun x _ => hrad x)
        (fun x _ hx hW => hboth.2.2.2 x (by simpa [hd0] using hx) hW)
        (fun _ _ h => by cases h) (fun _ _ _ _ _ => mem_univ _) hscale
    · obtain ⟨he,hu',hv'⟩ := hzero
      subst k
      exact fair_zero_contact_case q g W hD hrr hC hM hC₀C hC₀B (by dsimp [E₀]; positivity)
        (by linarith) (by simpa using hkr') hrw (by linarith) hcut hAr hcg hdist hmove hpay hu' hv' hcontact hscale
    · exact G.fair_corrector_case W Φ hD hrr hk hC hC' hC₀C hC₀sum (le_max_left _ _) (by linarith)
        hkr' hrw hsize hfit hΦfit hAr hcg hdist hmove' hcontact hmono hanchor hΦbound hcorrect hscale
  obtain ⟨H⟩ := hCase
  have hEr : E₀≤r := by
    have hh := (le_div_iff₀ (show 0<4*C₀ by positivity)).mp hE
    have hEpos : 0≤E₀ := by dsimp [E₀]; positivity
    linarith only [hh,hr,mul_le_mul_of_nonneg_right hδ' hr.le,mul_nonneg (show 0≤C₀-1 by linarith) hEpos]
  apply line_case_contradiction G .fair h hD' hM (by linarith : 0<C₀) hC₁ (by unfold C₁; linarith)
    (rA := A) rfl hδ hδ' hrr hEr hE ha ha' ha'' hτ hk hrk (by linarith only [hrt] : 1≤τ*(a*r)) hra hτD hshort
    h₁₂.le hu hbc hξ₁ hξ₂ hrJ hgap (by simpa using hlist) (by simpa using hterminal) hq hqm hqp hm hm' hp hp'
    hdist hmove' hpay (lineBall D) (fun x t y => lineBall_mem hdist D x y t)
    (fun l h₁ h₂ => by obtain ⟨h₃,h₄,h₅,_,_,_⟩ := hann l h₁ h₂; exact ⟨h₃,h₄,h₅⟩) houter H hgood hlow

end
end FiniteRange.Games
