import FiniteRange.Games.Assembly.LineBallCase
import FiniteRange.Games.Assembly.LineContactEvent
import FiniteRange.Games.Assembly.LineLeftGeometry
import FiniteRange.Games.Assembly.FairCrossing

/-! L9 zero displacement pair with cutoff k=1. The height-drop search
finds either a two-sided radial bound or an excessive bond. All actual
stationary plans avoid that bond in each of the two orders, using only
the local ordered-height comparison of A_R. -/
open Set
namespace FiniteRange.Games
noncomputable section

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
/-- The comparison used to exclude a bond only needs ordered heights on
its bounded neighborhood. -/
theorem local_crossing_strict (q : I→J→ℤ) (g : ℤ→I→J→ℝ) (W : ℤ→ℝ)
    {D x y : ℤ} (hD : 0≤D) (hy₁ : x+1≤y) (_hy₂ : y≤x+D)
    {M C R window : ℝ} (_hM : 0≤M) (hC : 0≤C) (hfit : window+(D:ℝ)≤R)
    (hxw : -window≤(x:ℝ)) (hx0 : x<0)
    (hpay : ∀ x i j, |g x i j|≤M) (hmove : ∀ i j, |q i j|≤D)
    (horder : ∀ x z : ℤ, |(x:ℝ)|≤R+D → |(z:ℝ)|≤R+D → x<z → W z-W x≤C*((z-x:ℤ):ℝ))
    (hdrop : 2*M+3*C*(D:ℝ)<W x-W (x+1))
    (i j : I) (a b : J) (hcross : y+q i a≤x) (hsafe : 0≤q j b) :
    g y i a-W (y+q i a)<g y j b-W (y+q j b) := by
  have hcrossD := (abs_le.mp (hmove i a)).1
  have hsafeD := (abs_le.mp (hmove j b)).2
  have hxR : |(x:ℝ)|≤R+D := by
    rw [abs_of_nonpos (by exact_mod_cast hx0.le)]
    have hD' : 0≤(D:ℝ) := by exact_mod_cast hD
    linarith
  have hx1R : |((x+1:ℤ):ℝ)|≤R+D := by
    have hnonpos : x+1≤0 := by omega
    rw [abs_of_nonpos (by exact_mod_cast hnonpos)]
    push_cast
    have hd : 0≤(D:ℝ) := by exact_mod_cast hD
    linarith
  have hzR : |((y+q i a:ℤ):ℝ)|≤R+D := by
    rw [abs_of_nonpos (by exact_mod_cast (show y+q i a≤0 by omega))]
    have hh : x-(y+q i a)≤D := by omega
    have hh' : ((x-(y+q i a):ℤ):ℝ)≤D := by exact_mod_cast hh
    push_cast at hh' ⊢
    have hD' : 0≤(D:ℝ) := by exact_mod_cast hD
    linarith
  have hsafeR : |((y+q j b:ℤ):ℝ)|≤R+D := by
    apply abs_le.mpr
    have hlow : x≤y+q j b := by omega
    have hhigh : y+q j b≤x+2*D := by omega
    have hl : (x:ℝ)≤(y+q j b:ℤ) := by exact_mod_cast hlow
    have hh : ((y+q j b:ℤ):ℝ)≤(x:ℝ)+2*(D:ℝ) := by exact_mod_cast hhigh
    have hD' : 0≤(D:ℝ) := by exact_mod_cast hD
    have hx' : (x:ℝ)≤0 := by exact_mod_cast hx0.le
    exact ⟨by linarith,by linarith⟩
  have hleft : W x-W (y+q i a)≤C*(D:ℝ) := by
    by_cases he : y+q i a=x
    · rw [he,sub_self]; positivity
    · exact (horder _ _ hzR hxR (by omega)).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (show x-(y+q i a)≤D by omega)) hC)
  have hright : W (y+q j b)-W (x+1)≤C*(2*(D:ℝ)) := by
    by_cases he : y+q j b=x+1
    · rw [he,sub_self]; positivity
    · have hh := horder _ _ hx1R hsafeR (by omega)
      have hdist : ((y+q j b-(x+1):ℤ):ℝ)≤2*(D:ℝ) := by exact_mod_cast (show y+q j b-(x+1)≤2*D by omega)
      exact hh.trans (mul_le_mul_of_nonneg_left hdist hC)
  nlinarith [(abs_le.mp (hpay y i a)).2,(abs_le.mp (hpay y j b)).1]

/-- Both optimal plans avoid the bond given strict crossing comparison. -/
theorem fair_avoid_crossing (q : I→J→ℤ) (g : ℤ→I→J→ℝ) (W : ℤ→ℝ) (x y : ℤ)
    (hu : maxFirstMove q=0) (hv : minFirstMove q=0)
    (hstrict : ∀ i j a b, y+q i a≤x → 0≤q j b →
      g y i a-W (y+q i a)<g y j b-W (y+q j b)) :
    (∀ j, x<y+q ((latticeGame q g).planFirst W y) j) ∧
    ∀ j, x<y+q ((latticeGame q g).planSecond W y j) j := by
  obtain ⟨⟨i,hi⟩,hcol⟩ := zero_moves_safe q hu hv
  let P := fun i j => g y i j-W (y+q i j)
  let i₁ := (latticeGame q g).planFirst W y
  constructor
  · intro j
    by_contra! hj
    change y+q i₁ j≤x at hj
    have hmax : finiteMin (P i)≤finiteMin (P i₁) := le_argmax (fun i => finiteMin (P i)) i
    have hmin := hmax.trans (finiteMin_le (P i₁) j)
    let j' := argmin (P i)
    have hh := hstrict i₁ i j j' hj (hi j')
    exact (not_lt_of_ge hmin) hh
  · intro j
    by_contra! hj
    obtain ⟨i',hi'⟩ := hcol j
    let i₂ := (latticeGame q g).planSecond W y j
    change y+q i₂ j≤x at hj
    have hmax := le_argmax (fun i => P i j) i'
    have hh := hstrict i₂ i' j j hj hi'
    exact (not_lt_of_ge hmax) hh

/-- The actual k=1 zero-pair contact supplies a LineContactCase, either
on both sides or on a domain starting to the right of an excessive bond. -/
theorem fair_zero_contact_case (q : I→J→ℤ) (g : ℤ→I→J→ℝ) (W : ℤ→ℝ)
    {D r : ℕ} (hD : 1≤D) (hr : 0<r) {R window C C₀ E₀ A J₀ M c k₁ : ℝ}
    (hC : 0≤C) (hM : 0≤M) (hC₀ : C≤C₀) (hC₁ : 2*M+3*C*(D:ℝ)+1≤C₀) (hE : 0≤E₀)
    (hJ₀ : 0<J₀) (hkr : 2≤(r:ℝ)/J₀) (hrw : (r:ℝ)≤window) (hfit : window+(D:ℝ)≤R)
    (hcut : (2*M+3*C*(D:ℝ)+1)*window<R) (hinner : (A+1)*(r:ℝ)<R) (hk₁ : k₁≤c)
    (hdist : ∀ x y : ℤ, dist x y=|((y-x:ℤ):ℝ)|)
    (hmove : ∀ i j, |q i j|≤(D:ℤ)) (hpay : ∀ x i j, |g x i j|≤M)
    (hu : maxFirstMove q=0) (hv : minFirstMove q=0)
    (hcontact : (latticeGame q g).IsLineContact .fair D c R 0 (fun x z => 1≤z-x) (fun x z => C*((z-x:ℤ):ℝ)) W)
    (hscale : ∀ l : ℝ, (r:ℝ)/J₀≤l → l≤J₀*(r:ℝ) →
      let t := ⌊l/(32*(D:ℝ))⌋₊
      (D:ℝ)*t≤l/4 ∧ l+(D:ℝ)*t≤window ∧ C₀*(l+(D:ℝ)*t+E₀)<R) :
    Nonempty (LineContactCase (latticeGame q g) .fair D A r J₀ C₀ E₀ c k₁ 1) := by
  let G := latticeGame q g
  let B := 2*M+3*C*(D:ℝ)+1
  let N := ⌊window⌋₊
  have hD0 : 0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have hr0 : 0<(r:ℝ) := by exact_mod_cast hr
  have hw0 : 0<window := hr0.trans_le hrw
  have hwR : window≤R := by linarith
  have hC₀' := hC.trans hC₀
  have hd0 (x : ℤ) : dist x 0=|(x:ℝ)| := by rw [hdist,zero_sub,Int.cast_neg,abs_neg]
  have hc (x : ℤ) (hx : |(x:ℝ)|≤R) (hW : W x<R) : G.S .fair W x≤W x-c :=
    hcontact.2.2.2 x (by simpa [hd0] using hx) hW
  have horder (x z : ℤ) (hx : |(x:ℝ)|≤R+D) (hz : |(z:ℝ)|≤R+D) (h : x<z) :=
    hcontact.2.2.1 x z (by simpa [hd0] using hx) (by simpa [hd0] using hz) (by omega : 1≤z-x)
  have hright (x : ℤ) (hx : 1≤x) (hR : |(x:ℝ)|≤R+D) : W x≤C*(x:ℝ) := by
    have h := horder 0 x (by simp; linarith) hR (by omega)
    simpa [hcontact.1] using h
  have hmove' : ∀ x i j, dist (G.next x i j) x≤D := by
    intro x i j
    change dist (x+q i j) x≤D
    rw [hdist,show x-(x+q i j)= -(q i j) by omega,Int.cast_neg,abs_neg]
    exact_mod_cast hmove i j
  have hradRight (x : ℤ) (hx : 1≤x) (hxw : |(x:ℝ)|≤window) : W x≤C₀*(|(x:ℝ)|+E₀) := by
    have hh := hright x hx (by linarith)
    have hx0 : 0≤(x:ℝ) := by exact_mod_cast (show 0≤x by omega)
    rw [abs_of_nonneg hx0]
    nlinarith [mul_le_mul_of_nonneg_right hC₀ hx0,mul_nonneg hC₀' hE]
  rcases last_excessive_drop W (B := B) hcontact.1 N with hgood | ⟨x,hx₁,hx₂,hdrop,hsmall⟩
  · have hrad (z : ℤ) (hz : |(z:ℝ)|≤window) : W z≤C₀*(|(z:ℝ)|+E₀) := by
      by_cases h : 1≤z
      · exact hradRight z h hz
      · have hz0 : z≤0 := by omega
        let n := (-z).toNat
        have hn : (n:ℤ)=-z := by dsimp [n]; omega
        have hn' : (n:ℝ)=|(z:ℝ)| := by rw [abs_of_nonpos (by exact_mod_cast hz0)]; exact_mod_cast hn
        have hnN : n≤N := Nat.le_floor (by rw [hn']; exact hz)
        have hh := hgood n hnN
        rw [hn,neg_neg,hn'] at hh
        nlinarith [mul_le_mul_of_nonneg_right hC₁ (abs_nonneg (z:ℝ)),mul_nonneg hC₀' hE]
    exact G.ball_contact_case .fair W univ true hD0 hJ₀ hC₀' (by norm_num) (by simpa using hkr) hr0 hrw hwR hinner hk₁
      hdist hmove' hcontact.2.1 (fun _ _ => mem_univ _) (fun z _ => hrad z)
      (fun z _ => hc z) (fun _ _ h => by cases h) (fun _ _ _ _ _ => mem_univ _) hscale
  · let L := {z : ℤ | x<z}
    have hxw : -window≤(x:ℝ) := by
      have hN : (N:ℝ)≤window := Nat.floor_le hw0.le
      have hh : -(N:ℝ)≤x := by exact_mod_cast hx₁
      linarith
    have hleft (z : ℤ) (hz : z∈L) (hz' : z<1) : G.S .fair W z+k₁≤W z := by
      have hz0 : z≤0 := by omega
      let n := (-z).toNat
      have hn : (n:ℤ)=-z := by dsimp [n]; omega
      have hzL : x< -(n:ℤ) := by rw [hn,neg_neg]; exact hz
      have hh := hsmall n hzL
      rw [hn,neg_neg] at hh
      have hn' : (n:ℝ)=|(z:ℝ)| := by rw [abs_of_nonpos (by exact_mod_cast hz0)]; exact_mod_cast hn
      rw [hn'] at hh
      have hzabs : |(z:ℝ)|≤window := by
        rw [abs_of_nonpos (by exact_mod_cast hz0)]
        have h : (x:ℝ)<z := by exact_mod_cast hz
        linarith
      have hW := hh.trans_lt ((mul_le_mul_of_nonneg_left hzabs (show 0≤B by dsimp [B]; positivity)).trans_lt hcut)
      have h := hc z (hzabs.trans hwR) hW
      linarith
    have hclosure : ∀ z∈L, ∀ y, G.ControlledSuccessor .fair W z y → y∈L := by
      intro z hz y hy
      by_contra! hyL
      change x<z at hz
      have hyx : y≤x := le_of_not_gt hyL
      have hdrop' : 2*M+3*C*((D:ℤ):ℝ)<W x-W (x+1) := by
        unfold B at hdrop
        rw [Int.cast_natCast]
        linarith only [hdrop]
      obtain ⟨j,hj |hj⟩ : ∃ j, y=G.planNext .maxFirst W z j ∨ y=G.planNext .minFirst W z j :=
        by simpa [Game.ControlledSuccessor] using hy
      · change y=z+q (G.planFirst W z) j at hj
        have hz₁ : x+1≤z := by omega
        have hz₂ : z≤x+(D:ℤ) := by have hh := (abs_le.mp (hmove (G.planFirst W z) j)).1; omega
        have hsafe := (fair_avoid_crossing q g W x z hu hv (local_crossing_strict q g W (by positivity) hz₁ hz₂
          hM hC hfit hxw hx₂ hpay hmove horder hdrop')).1 j
        change x<z+q (G.planFirst W z) j at hsafe
        omega
      · change y=z+q (G.planSecond W z j) j at hj
        have hz₁ : x+1≤z := by omega
        have hz₂ : z≤x+(D:ℤ) := by have hh := (abs_le.mp (hmove (G.planSecond W z j) j)).1; omega
        have hsafe := (fair_avoid_crossing q g W x z hu hv (local_crossing_strict q g W (by positivity) hz₁ hz₂
          hM hC hfit hxw hx₂ hpay hmove horder hdrop')).2 j
        change x<z+q (G.planSecond W z j) j at hsafe
        omega
    exact G.ball_contact_case .fair W L false hD0 hJ₀ hC₀' (by norm_num) (by simpa using hkr) hr0 hrw hwR hinner hk₁
      hdist hmove' hcontact.2.1 (fun z hz => by have h : 1≤z := (by simpa using hz); exact (by omega : x<z))
      (fun z hz => hradRight z (by simpa using hz)) (fun z _ => hc z)
      (fun z hz _ => hleft z hz) (fun z hz _ => hclosure z hz) hscale

end
end FiniteRange.Games
