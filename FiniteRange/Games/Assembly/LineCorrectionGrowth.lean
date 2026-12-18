import FiniteRange.Games.Assembly.LineExteriorCommon
import FiniteRange.Games.Assembly.LineCorrector

/-! L9. The actual bounded triangular correction plus the primitive of
the nonnegative interval peaks yields both the required one-turn
inequality and the growth bound from the same sample. -/
open Set
open scoped BigOperators
namespace FiniteRange.Games
noncomputable section

theorem leftIntervalSum_add_const (Y : ℤ→ℝ) (B : ℝ) (n : ℕ) (z : ℤ) :
    leftIntervalSum (fun x => B+Y x) n z=B*n+leftIntervalSum Y n z := by
  induction n generalizing z with
  | zero => simp [leftIntervalSum]
  | succ n ih => simp only [leftIntervalSum,ih,Nat.cast_succ]; ring

theorem leftIntervalSum_drops (U d : ℤ→ℝ) (hd : ∀ z, U z-U (z+1)=d z)
    (n : ℕ) (z : ℤ) :
    leftIntervalSum d n z=U (z+1-(n:ℤ))-U (z+1) := by
  induction n generalizing z with
  | zero => simp [leftIntervalSum]
  | succ n ih =>
    rw [leftIntervalSum,ih,← hd z]
    have h₁ : z-1+1=z := by omega
    have h₂ : z-(n:ℤ)=z+1-((n+1:ℕ):ℤ) := by omega
    rw [h₁,h₂]
    ring

def correctionGrowthConstant (M B K C : ℝ) (anchor : ℤ) : ℝ :=
  C*(anchor:ℝ)+1+2*B+(2*M+2*B+1+K)*((anchor:ℝ)+1)+K

theorem normalized_steep_growth (Y ψ : ℤ→ℝ) {M B K C E : ℝ}
    (hM : 0≤M) (hB : 0≤B) (hK : 0≤K) (hC : 0≤C) (hE : 1≤E)
    (hY : ∀ z, 0≤Y z) (hψ : ∀ z, |ψ z|≤B)
    (anchor : ℤ) (ha : 0≤anchor) (window : ℝ)
    (hsum : ∀ x : ℤ, -(2*window)≤(x:ℝ) → x≤anchor →
      leftIntervalSum Y (anchor-x).toNat (anchor-1)≤K*(((anchor-x).toNat:ℝ)+E)) :
    ∃ U Φ : ℤ→ℝ, (∀ z, Φ z=U z+ψ z) ∧ Φ anchor=C*(anchor:ℝ)+1 ∧
      (∀ z, U z-U (z+1)=2*M+2*B+1+Y z) ∧
      (∀ z, 2*M<Φ z-Φ (z+1)) ∧
      ∀ x : ℤ, -(2*window)≤(x:ℝ) → x≤anchor →
        Φ x≤correctionGrowthConstant M B K C anchor*(|(x:ℝ)|+E) := by
  obtain ⟨U,Φ,hΦ,hanchor,hdrop,hsteep⟩ :=
    normalized_steep_potential (M:=M) Y ψ hY hψ anchor (C*(anchor:ℝ)+1)
  refine ⟨U,Φ,hΦ,hanchor,hdrop,hsteep,?_⟩
  intro x hx hx'
  let n := (anchor-x).toNat
  let B₀ := 2*M+2*B+1
  have hn : (n:ℤ)=anchor-x := Int.toNat_of_nonneg (sub_nonneg.mpr hx')
  have hn' : (n:ℝ)=(anchor:ℝ)-(x:ℝ) := by exact_mod_cast hn
  have hdrop' : ∀ z, U z-U (z+1)=B₀+Y z := hdrop
  have hh := leftIntervalSum_drops U (fun z => B₀+Y z) hdrop' n (anchor-1)
  rw [leftIntervalSum_add_const,show anchor-1+1=anchor by omega,hn,
    show anchor-(anchor-x)=x by omega] at hh
  have hsum' := hsum x hx hx'
  change leftIntervalSum Y n (anchor-1)≤K*((n:ℝ)+E) at hsum'
  have hP : Φ x≤C*(anchor:ℝ)+1+2*B+(B₀+K)*(n:ℝ)+K*E := by
    have h₁ := (abs_le.mp (hψ x)).2
    have h₂ := (abs_le.mp (hψ anchor)).1
    linarith only [hΦ x,hΦ anchor,hanchor,hh,hsum',h₁,h₂]
  have ha' : 0≤(anchor:ℝ) := by exact_mod_cast ha
  have hnum : (n:ℝ)≤((anchor:ℝ)+1)*(|(x:ℝ)|+E) := by
    rw [hn']
    have h₁ := neg_le_abs (x:ℝ)
    have h₂ := mul_nonneg ha' (abs_nonneg (x:ℝ))
    have h₃ := mul_le_mul_of_nonneg_left hE ha'
    nlinarith only [h₁,h₂,h₃,hE]
  have hu : 1≤|(x:ℝ)|+E := by linarith only [abs_nonneg (x:ℝ),hE]
  have he : E≤|(x:ℝ)|+E := by linarith only [abs_nonneg (x:ℝ)]
  have hC₀ : 0≤C*(anchor:ℝ)+1+2*B := by positivity
  have hBK : 0≤B₀+K := by dsimp [B₀]; positivity
  have h₁ := mul_le_mul_of_nonneg_left hu hC₀
  have h₂ := mul_le_mul_of_nonneg_left hnum hBK
  have h₃ := mul_le_mul_of_nonneg_left he hK
  dsimp [correctionGrowthConstant,B₀] at *
  linarith only [hP,h₁,h₂,h₃]

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem fairTie_abs_le (q : I→J→ℤ) (g : I→J→ℝ) {M : ℝ}
    (hg : ∀ i j, |g i j|≤M) : |fairTie q g|≤M := by
  obtain ⟨⟨i,_,hi⟩,_⟩ := maxTie_spec (fun i => minMove (q i)) (fun i => minTie (q i) (g i))
  obtain ⟨⟨j,_,hj⟩,_⟩ := minTie_spec (q i) (g i)
  obtain ⟨⟨j',_,hj'⟩,_⟩ := minTie_spec (fun j => maxMove (fun i => q i j))
    (fun j => maxTie (fun i => q i j) (fun i => g i j))
  obtain ⟨⟨i',_,hi'⟩,_⟩ := maxTie_spec (fun i => q i j') (fun i => g i j')
  have h₁ : maxFirstTie q g=g i j := by unfold maxFirstTie; rw [← hi,← hj]
  have h₂ : minFirstTie q g=g i' j' := by unfold minFirstTie; rw [← hj',← hi']
  unfold fairTie
  rw [h₁,h₂]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp (hg i j)).1,(abs_le.mp (hg i' j')).1],
    by linarith only [(abs_le.mp (hg i j)).2,(abs_le.mp (hg i' j')).2]⟩

/-- A finite maximum over a slightly enlarged interval of offsets.
The two extra endpoints preserve the negative-mean estimate. -/
def lineExcess (a m : ℕ) (A : ℤ→ℝ) (b : ℝ) (right : Bool) (z : ℤ) : ℝ :=
  finiteMax fun j : Fin (2*a+1) =>
    let v := lineAverage (a:ℤ) A m (z+(j.val:ℤ)-(a:ℤ))
    if right then 2*(v-b)/(a:ℝ)^2 else 2*(b-v)/(a:ℝ)^2

theorem lineExcess_dominates (a m : ℕ) (A : ℤ→ℝ) (b : ℝ) (right : Bool) (z i : ℤ)
    (hi : |i|<(a:ℤ)) :
    (if right then 2*(lineAverage (a:ℤ) A m (z+i)-b)/(a:ℝ)^2
      else 2*(b-lineAverage (a:ℤ) A m (z+i))/(a:ℝ)^2)≤lineExcess a m A b right z := by
  have h := abs_lt.mp hi
  let j : Fin (2*a+1) := ⟨(i+(a:ℤ)).toNat,by omega⟩
  have hj : (j.val:ℤ)=i+(a:ℤ) := Int.toNat_of_nonneg (by omega)
  have hh := le_finiteMax (fun j : Fin (2*a+1) =>
    let v := lineAverage (a:ℤ) A m (z+(j.val:ℤ)-(a:ℤ))
    if right then 2*(v-b)/(a:ℝ)^2 else 2*(b-v)/(a:ℝ)^2) j
  dsimp only at hh
  rw [hj,show z+(i+(a:ℤ))-(a:ℤ)=z+i by ring] at hh
  exact hh

def lineExcessPeak (right : Bool) (X : ℤ→ℝ) : ℤ→ℝ :=
  if right then rightIntervalPeak X else leftIntervalPeak X

def lineExcessSum (right : Bool) (X : ℤ→ℝ) : ℕ→ℤ→ℝ :=
  if right then rightIntervalSum X else leftIntervalSum X

theorem line_tie_correction_from_excess (q : I→J→ℤ) (g : ℤ→I→J→ℝ) {D : ℕ} {k : ℤ}
    (hk : 1≤k) {M C K c k₁ b' window E : ℝ} (hM : 0≤M) (hC : 0≤C) (hK : 0≤K)
    (hb' : b'<c) (hE : 1≤E) (hpay : ∀ x i j, |g x i j|≤M)
    {a m : ℕ} (ha : 0<a) (hm : 0<m) (hu : maxFirstMove q= -(a:ℤ)) (hv : minFirstMove q=(a:ℤ))
    (right : Bool)
    (X : ℤ→ℝ) (hX : X=lineExcess a m (fun x => fairTie q (g x)) (if right then b' else k₁) right)
    (hfinite : ∀ z, BddAbove (Set.range fun n => lineExcessSum right X n z))
    (hsum : ∀ x : ℤ, -(2*window)≤(x:ℝ) → x≤k+(D:ℤ) →
      leftIntervalSum (lineExcessPeak right X) (k+(D:ℤ)-x).toNat (k+(D:ℤ)-1)≤
        K*(((k+(D:ℤ)-x).toNat:ℝ)+E)) :
    let B := M*(∑ j∈Finset.range m, ((j:ℝ)+1)^2)/(m:ℝ)
    LineTieCorrection q g D k C (correctionGrowthConstant M B K C (k+(D:ℤ))) window E c k₁ := by
  let A := fun x => fairTie q (g x)
  let Abar := lineAverage (a:ℤ) A m
  let ψ := lineCorrection (a:ℤ) A m
  let B := M*(∑ j∈Finset.range m, ((j:ℝ)+1)^2)/(m:ℝ)
  let Y := lineExcessPeak right X
  have hB : 0≤B := by dsimp [B]; positivity
  have hψ : ∀ z, |ψ z|≤B := lineCorrection_bound _ _ hM (fun z => fairTie_abs_le q (g z) (hpay z)) hm
  have hψlap : ∀ z, lineLap (a:ℤ) ψ z=A z-Abar z := lineCorrection_lap _ _ hm
  have hY : ∀ z, 0≤Y z := by
    intro z
    cases right
    · exact leftIntervalPeak_nonneg X z (hfinite z)
    · exact rightIntervalPeak_nonneg X z (hfinite z)
  obtain ⟨U,Φ,hΦ,hanchor,hdrop,hsteep,hgrowth⟩ :=
    normalized_steep_growth Y ψ hM hB hK hC hE hY hψ (k+(D:ℤ)) (by omega) window hsum
  have hslope : StrictAnti Φ := strictAnti_int_of_succ_lt fun z => by linarith only [hsteep z,hM]
  have hbell (z : ℤ) : (latticeGame q g).S .fair Φ z=Φ z+lineLap (a:ℤ) Φ z-A z := by
    rw [fair_steep_identity q g Φ z hM hpay hsteep hu hv]
    dsimp [lineLap,A]
    ring
  have hsplit (z : ℤ) : lineLap (a:ℤ) Φ z=lineLap (a:ℤ) U z+lineLap (a:ℤ) ψ z := by
    simp only [lineLap,hΦ]
    ring
  refine ⟨Φ,hslope,by push_cast at hanchor; exact hanchor,hgrowth,?_⟩
  cases right
  · let d := fun z => -(2*M+2*B+1+Y z)
    have hd (z : ℤ) : d z=(-U z)-(-U (z+1)) := by dsimp [d]; linarith only [hdrop z]
    have hcurv (z i : ℤ) (hi : |i|<(a:ℤ)) :
        2*(k₁-Abar z)/(a:ℝ)^2≤d (z+i-1)-d (z+i) := by
      have hh := lineExcess_dominates a m A k₁ false (z+i) (-i) (by simpa only [abs_neg] using hi)
      simp only [Bool.false_eq_true,if_false,show z+i+-i=z by ring] at hh
      have h'' : 2*(k₁-Abar z)/(a:ℝ)^2≤X (z+i) := by
        rw [hX]
        exact hh
      dsimp [d,Y,lineExcessPeak]
      have h''' := leftIntervalPeak_gain X hfinite (z+i)
      linarith only [h'',h''']
    refine Or.inr fun z => ?_
    have hU := large_step_lap_lower (fun z => -U z) d hd ha z (k₁-Abar z) (hcurv z)
    have he : lineLap (a:ℤ) (fun z => -U z) z= -lineLap (a:ℤ) U z := by unfold lineLap; ring
    rw [he] at hU
    rw [hbell,hsplit,hψlap]
    linarith only [hU]
  · let d := fun z => 2*M+2*B+1+Y z
    have hd (z : ℤ) : d z=U z-U (z+1) := (hdrop z).symm
    have hcurv (z i : ℤ) (hi : |i|<(a:ℤ)) :
        2*(Abar z-b')/(a:ℝ)^2≤d (z+i-1)-d (z+i) := by
      have hh := lineExcess_dominates a m A b' true (z+i) (-i) (by simpa only [abs_neg] using hi)
      simp only [if_true,show z+i+-i=z by ring] at hh
      have h'' : 2*(Abar z-b')/(a:ℝ)^2≤X (z+i) := by rw [hX]; exact hh
      have h' := rightIntervalPeak_gain X hfinite (z+i)
      dsimp [d,Y,lineExcessPeak]
      linarith only [h'',h']
    refine Or.inl ⟨b',hb',fun z => ?_⟩
    have hU := large_step_lap_lower U d hd ha z (Abar z-b') (hcurv z)
    rw [hbell,hsplit,hψlap]
    linarith only [hU]

end
end FiniteRange.Games
