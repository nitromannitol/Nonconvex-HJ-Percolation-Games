import FiniteRange.Games.Assembly.LineLeftGeometry
import FiniteRange.Games.Assembly.LineBallCase
import FiniteRange.Games.Assembly.LineContactEvent
import FiniteRange.Games.Assembly.LineCorrectorPatch

/-! L9 positive symmetric jump: the actual ordered one-sided contact
and the steep corrector give a two-sided height estimate or a right-only
extension at drift k₁. This supplies the LineContactCase certificate
used by the common hull/barrier contradiction. -/
open Set
namespace FiniteRange.Games
noncomputable section
namespace Game

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- The deterministic dichotomy from the two possible correctors. The
corrector bounds are the conclusion of the concentrated excess sums;
all other inputs are the actual A_R witness and deterministic scales. -/
theorem fair_corrector_case (G : Game ℤ I J) (W Φ : ℤ→ℝ)
    {D r : ℕ} (hD : 1≤D) (hr : 0<r) {k : ℤ} (hk : 1≤k)
    {R window C C' C₀ E₀ A J₀ c k₁ : ℝ}
    (hC : 0≤C) (hC' : 0≤C') (hC₀ : C≤C₀)
    (hC₁ : C'+C'*(2*(D:ℝ)+2*(k:ℝ))+C*(2*(D:ℝ)+3*(k:ℝ))≤C₀)
    (hE : 1≤E₀) (hJ₀ : 0<J₀) (hkr : 2*(k:ℝ)≤(r:ℝ)/J₀)
    (hrw : (r:ℝ)≤window) (hsize : 2*(D:ℝ)+2*(k:ℝ)≤window)
    (hfit : 2*window+(k:ℝ)+(D:ℝ)≤R)
    (hΦfit : C'*(2*window+(k:ℝ)+(D:ℝ)+E₀)<R)
    (hinner : (A+1)*(r:ℝ)<R) (hk₁ : k₁≤c)
    (hdist : ∀ x y : ℤ, dist x y=|((y-x:ℤ):ℝ)|)
    (hmove : ∀ x i j, dist (G.next x i j) x≤D)
    (hcontact : G.IsLineContact .fair D c R 0 (fun x z => k≤z-x) (fun x z => C*((z-x:ℤ):ℝ)) W)
    (hΦmono : StrictAnti Φ) (hanchor : Φ (k+(D:ℤ))=C*((k:ℝ)+(D:ℝ))+1)
    (hΦbound : ∀ x : ℤ, -(2*window)≤(x:ℝ) → x≤k+(D:ℤ) → Φ x≤C'*(|(x:ℝ)|+E₀))
    (hcorrect : (∃ b', b'<c ∧ ∀ x, Φ x-b'≤G.S .fair Φ x) ∨
      (∀ x, G.S .fair Φ x≤Φ x-k₁))
    (hscale : ∀ l : ℝ, (r:ℝ)/J₀≤l → l≤J₀*(r:ℝ) →
      let t := ⌊l/(32*(D:ℝ))⌋₊
      (D:ℝ)*t≤l/4 ∧ l+(D:ℝ)*t≤window ∧ C₀*(l+(D:ℝ)*t+E₀)<R) :
    Nonempty (LineContactCase G .fair D A r J₀ C₀ E₀ c k₁ k) := by
  have hD0 : 0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have hr0 : 0<(r:ℝ) := by exact_mod_cast hr
  have hk0 : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hC₀' := hC.trans hC₀
  have hwR : window≤R := by linarith
  have hd0 (x : ℤ) : dist x 0=|(x:ℝ)| := by rw [hdist,zero_sub,Int.cast_neg,abs_neg]
  have hc (x : ℤ) (hx : |(x:ℝ)|≤R) (hW : W x<R) : G.S .fair W x≤W x-c :=
    hcontact.2.2.2 x (by simpa [hd0] using hx) hW
  have horder (x z : ℤ) (hx : |(x:ℝ)|≤R+D) (hz : |(z:ℝ)|≤R+D) (h : k≤z-x) :=
    hcontact.2.2.1 x z (by simpa [hd0] using hx) (by simpa [hd0] using hz) h
  have hright (x : ℤ) (hx : k≤x) (hR : |(x:ℝ)|≤R+D) : W x≤C*(x:ℝ) := by
    have h := horder 0 x (by simp; linarith) hR (by simpa using hx)
    simpa [hcontact.1] using h
  have hΦnonneg (x : ℤ) (hx : x<k) : 0≤Φ x := by
    have hh := hΦmono.antitone (show x≤k+(D:ℤ) by omega)
    rw [hanchor] at hh
    exact (by positivity : 0≤C*((k:ℝ)+(D:ℝ))+1).trans hh
  have hΦW (x : ℤ) (hx : k≤x) (hx' : x≤k+(D:ℤ)) : W x≤Φ x := by
    have hh := hΦmono.antitone hx'
    rw [hanchor] at hh
    have hx0 : 0≤(x:ℝ) := by exact_mod_cast (show 0≤x by omega)
    have hxR : |(x:ℝ)|≤R+D := by rw [abs_of_nonneg hx0]; have ht : (x:ℝ)≤(k:ℝ)+D := (by exact_mod_cast hx'); linarith
    have hW := hright x hx hxR
    have hWx := mul_le_mul_of_nonneg_left (show (x:ℝ)≤(k:ℝ)+D by exact_mod_cast hx') hC
    linarith
  have hjump (x : ℤ) (i : I) (j : J) : |G.next x i j-x|≤(D:ℤ) := by
    have hh := hmove x i j
    rw [dist_comm,hdist] at hh
    exact_mod_cast hh
  by_cases hstrips : ∀ t : ℤ, 2*(D:ℤ)+k≤t → (t:ℝ)≤2*window →
      ∃ z : ℤ, -t≤z ∧ z< -t+(D:ℤ) ∧ W z≤Φ z
  · have hrad (x : ℤ) (hx : |(x:ℝ)|≤window) : W x≤C₀*(|(x:ℝ)|+E₀) := by
      by_cases hxk : k≤x
      · have hh := hright x hxk (by linarith)
        have hx0 : 0≤(x:ℝ) := by exact_mod_cast (show 0≤x by omega)
        rw [abs_of_nonneg hx0]
        linarith only [hh,mul_le_mul_of_nonneg_right hC₀ hx0,mul_nonneg hC₀' (by linarith : 0≤E₀)]
      · let t := 2*(D:ℤ)+2*k+max 0 (-x)
        have ht₁ : 2*(D:ℤ)+k≤t := by dsimp [t]; omega
        have hmax : ((max 0 (-x):ℤ):ℝ)≤window := by
          rw [Int.cast_max,Int.cast_zero,Int.cast_neg]
          exact max_le (by linarith [abs_nonneg (x:ℝ)]) (by linarith [neg_le_abs (x:ℝ)])
        have ht₂ : (t:ℝ)≤2*window := by dsimp [t]; push_cast at *; linarith only [hmax,hsize]
        obtain ⟨z,hz₁,hz₂,hzW⟩ := hstrips t ht₁ ht₂
        have hzx₁ : k≤x-z := by dsimp [t] at hz₁ hz₂; omega
        have hzx₂ : x-z≤2*(D:ℤ)+3*k := by dsimp [t] at hz₁ hz₂; omega
        have hz0 : z≤0 := by omega
        have hzR : |(z:ℝ)|≤R+D := by
          rw [abs_of_nonpos (by exact_mod_cast hz0)]
          have hh : -(z:ℝ)≤(t:ℝ) := by exact_mod_cast (by omega : -z≤t)
          linarith
        have hzabs : |(z:ℝ)|≤|(x:ℝ)|+2*(D:ℝ)+2*(k:ℝ) := by
          rw [abs_of_nonpos (by exact_mod_cast hz0)]
          have hh : -(z:ℝ)≤(t:ℝ) := by exact_mod_cast (by omega : -z≤t)
          have ht' : (t:ℝ)≤2*(D:ℝ)+2*(k:ℝ)+|(x:ℝ)| := by
            dsimp [t]; push_cast
            linarith [max_le (abs_nonneg (x:ℝ)) (neg_le_abs (x:ℝ))]
          linarith
        have hΦz := hΦbound z (by have h : -(t:ℝ)≤z := (by exact_mod_cast hz₁); linarith only [ht₂,h]) (by omega)
        have hWz := horder z x hzR (hx.trans (by linarith)) hzx₁
        have hd : ((x-z:ℤ):ℝ)≤2*(D:ℝ)+3*(k:ℝ) := by exact_mod_cast hzx₂
        have hsum : W x≤ C'*(|(x:ℝ)|+E₀)+C'*(2*(D:ℝ)+2*(k:ℝ))+C*(2*(D:ℝ)+3*(k:ℝ)) := by
          linarith only [hzW,hΦz,hWz,mul_le_mul_of_nonneg_left hzabs hC',mul_le_mul_of_nonneg_left hd hC]
        linarith only [hsum,mul_le_mul_of_nonneg_right hC₁ (show 0≤|(x:ℝ)|+E₀ by positivity),
          mul_le_mul_of_nonneg_left (show 1≤|(x:ℝ)|+E₀ by linarith [abs_nonneg (x:ℝ)])
            (show 0≤C'*(2*(D:ℝ)+2*(k:ℝ))+C*(2*(D:ℝ)+3*(k:ℝ)) by positivity)]
    exact G.ball_contact_case .fair W univ true hD0 hJ₀ hC₀' hk hkr hr0 hrw hwR hinner hk₁
      hdist hmove hcontact.2.1 (fun _ _ => mem_univ _) (fun x _ => hrad x)
      (fun x _ => hc x) (fun _ _ h => (by cases h)) (fun _ _ _ _ _ => mem_univ _) hscale
  · push Not at hstrips
    obtain ⟨t,ht₁,ht₂,hfail⟩ := hstrips
    have ht : (D:ℤ)≤t := by omega
    have hleft (x : ℤ) (hx : -t≤x) (hx' : x< -t+(D:ℤ)) : Φ x<W x := hfail x hx hx'
    have hPhiR (x : ℤ) (hx : -t≤x) (hx' : x<k) : Φ x<R := by
      have hx₁ : -(2*window)≤(x:ℝ) := by have h : -(t:ℝ)≤x := (by exact_mod_cast hx); linarith only [ht₂,h]
      have hx₂ : x≤k+(D:ℤ) := by omega
      have hh := hΦbound x hx₁ hx₂
      have hxabs : |(x:ℝ)|≤2*window+(k:ℝ)+(D:ℝ) := by
        apply abs_le.mpr
        refine ⟨by linarith,?_⟩
        have ht : (x:ℝ)≤(k:ℝ)+(D:ℝ) := by exact_mod_cast hx₂
        linarith
      exact hh.trans_lt ((mul_le_mul_of_nonneg_left (by linarith : |(x:ℝ)|+E₀≤2*window+(k:ℝ)+D+E₀) hC').trans_lt hΦfit)
    have hwithin (x : ℤ) (hx : -t≤x) (hx' : x<k) : |(x:ℝ)|≤R := by
      apply abs_le.mpr
      constructor
      · have hh : -(t:ℝ)≤x := by exact_mod_cast hx
        linarith
      · have hh : (x:ℝ)≤k := by exact_mod_cast hx'.le
        linarith
    rcases hcorrect with ⟨b',hb,hcor⟩ | hcor
    · have hΦ0 : 0<Φ 0 := by
        have hh := hΦmono.antitone (show (0:ℤ)≤k+(D:ℤ) by omega)
        rw [hanchor] at hh
        exact (by positivity : 0<C*((k:ℝ)+(D:ℝ))+1).trans_le hh
      exact (G.corrector_strip_contradiction .fair W Φ (show (0:ℤ)≤D by positivity) ht hjump hb
        hcontact.2.1 hcontact.1 hΦ0 (fun x hx => hΦmono hx) hleft
        (fun x hx hx' => hPhiR x hx (by omega))
        (fun x hx hx' hW => hc x (hwithin x hx (by omega)) hW) hcor).elim
    · obtain ⟨hW',hWright,hLdrift,hRcomp⟩ := G.corrector_patch .fair W Φ
        (show (0:ℤ)≤D by positivity) (by omega) ht hjump hk₁ hcontact.2.1 hΦnonneg hleft hΦW
        (fun x hx hx' hW => hc x (hwithin x hx hx') (hW.trans_lt (hPhiR x hx hx'))) hcor
      let W' := patchedHeight W Φ t k
      refine G.ball_contact_case .fair W' univ false hD0 hJ₀ hC₀' hk hkr hr0 hrw hwR hinner hk₁
        hdist hmove hW' (fun _ _ => mem_univ _) ?_ ?_ (fun x _ _ hx => by linarith [hLdrift x hx])
        (fun _ _ _ _ _ => mem_univ _) hscale
      · intro x hx hxw
        have hxk : k≤x := by simpa using hx
        have hh := hright x hxk (hxw.trans (by linarith))
        unfold W'
        rw [hWright x hxk,abs_of_nonneg (by exact_mod_cast (show 0≤x by omega))]
        linarith only [hh,mul_le_mul_of_nonneg_right hC₀ (show 0≤(x:ℝ) by exact_mod_cast (show 0≤x by omega)),mul_nonneg hC₀' (by linarith : 0≤E₀)]
      intro x hx hxr hWx
      have hxk : k≤x := by simpa using hx
      unfold W' at hWx ⊢
      rw [hWright x hxk] at hWx ⊢
      exact (hRcomp x hxk).trans (hc x hxr hWx)

end Game
end
end FiniteRange.Games
