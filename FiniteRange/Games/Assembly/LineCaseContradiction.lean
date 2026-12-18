import FiniteRange.Games.Assembly.LineHullApplication
import FiniteRange.Games.Assembly.LineBarrierApplication

/-! L8/L9 common deterministic conclusion for the cases of the actual
ordered contact event. The case provides either both sides or a retained
left domain. The finite relative slope hull supplies the shell and the
exterior tests force its tested endpoint slopes above b. -/
open Set Filter FiniteRange.Shared
namespace FiniteRange.Games
noncomputable section

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Exact deterministic information obtained from the ordered-contact
case analysis. A is the radius of the (relative) slope body. The
relation 'both' determines whether the negative side is tested. -/
structure LineContactCase (G : Game ℤ I J) (rule : Rule)
    (D A r J₀ C₀ E₀ c k₁ : ℝ) (k : ℤ) where
  W : ℤ→ℝ
  L : Set ℤ
  both : Bool
  nonneg : ∀ x, 0≤W x
  admits : ∀ x, both=true ∨ k≤x → x∈L
  radial : ∀ x, both=true ∨ k≤x → |(x:ℝ)|≤r → W x≤C₀*(|(x:ℝ)|+E₀)
  annularContact : ∀ x : ℤ, both=true ∨ 0≤x → DiscreteBand r J₀ 0 (x:ℝ) →
    W x≤(A+1)*|(x:ℝ)| →
    (G.S rule)^[⌊|(x:ℝ)|/(32*D)⌋₊] W x≤W x-c*(⌊|(x:ℝ)|/(32*D)⌋₊:ℝ)
  inner : ∀ x∈L, (both=false ∧ x<k) ∨ (|(x:ℝ)|≤r ∧ W x≤(A+1)*r) →
    G.S rule W x+k₁≤W x
  closure : ∀ x∈L, (both=false ∧ x<k) ∨ (|(x:ℝ)|≤r ∧ W x≤(A+1)*r) →
    ∀ y, G.ControlledSuccessor rule W x y → y∈L

/-- Every age in the deterministic exterior window has its true tilted
average within ξ of the deterministic effective function. -/
def LineExteriorGood (G : Game ℤ I J) (rule : Rule) (h : ℝ→ℝ)
    (D A ξ γ τ₀ R : ℝ) : Prop :=
  ∀ (x : ℤ) (q : ℝ) (t : ℕ), |q|≤A → γ*R≤|(x:ℝ)| →
    τ₀*|(x:ℝ)|≤(t:ℝ) → D*t≤|(x:ℝ)|/4 → 0<t →
    |(G.tilt (fun z : ℤ => q*(z:ℝ))).average rule t x-h q|≤ξ

/-- The full deterministic incompatibility of the selected contact case,
exterior estimates, and arbitrarily late low observations at offset k. -/
theorem line_case_contradiction (G : Game ℤ I J) (rule : Rule) (h : ℝ→ℝ)
    {D M C₀ C₁ E₀ rA δ a τ γ τ₀ R ξ b c k₁ k₂ u : ℝ} {r n : ℕ} {k : ℤ}
    {q : ℕ→ℝ} {qMinus qPlus : ℝ}
    (hD : 1≤D) (hM : 0≤M) (hC₀ : 0<C₀) (hC₁ : 1≤C₁) (hC : 2*C₀≤C₁)
    (hA : rA=C₁+1) (hδ : 0<δ) (hδ' : δ≤1/8) (hr : 0<r)
    (hE : E₀≤r) (hε : E₀≤δ*(r:ℝ)/(4*C₀))
    (ha : 0<a) (ha' : a≤1) (ha'' : a≤δ/(4*C₀)) (hτ : 0<τ)
    (hk : 1≤k) (hkr : (k:ℝ)+D≤r) (hsize : 1≤τ*(a*r)) (hkfar : 2*(k:ℝ)≤a*r)
    (htau : D*τ≤1/4) (hshort : (M+|k₁|)*τ≤δ) (hgap : k₁≤k₂) (hu : u<k₁)
    (hbc : b<c) (hξ₁ : ξ≤(c-b)/2) (hξ₂ : k₂+ξ≤b)
    (hsizeHull : 64*D≤(r:ℝ)/(2^(n+1)*2)) (hgapHull : 4*δ≤(c-b)/(128*D))
    (hlist : SlopeList {q : ℝ | |q|≤C₁ ∧ h q≤b} 0 δ rA q n)
    (hterminal : Disjoint {q : ℝ | |q|≤C₁ ∧ h q≤b}
      (frontier (slopeBody (slopeHull q n) δ rA)))
    (hq : ∀ i≤n, ‖q i‖≤rA)
    (hqm : qMinus∈frontier (slopeBody (slopeHull q n) δ rA))
    (hqp : qPlus∈frontier (slopeBody (slopeHull q n) δ rA))
    (hm : -rA≤qMinus) (hm' : qMinus≤ -δ) (hp : δ≤qPlus) (hp' : qPlus≤rA)
    (hdist : ∀ x y : ℤ, dist x y=|((y-x:ℤ):ℝ)|)
    (hmove : ∀ x i j, dist (G.next x i j) x≤D) (hpay : ∀ x i j, |G.reward x i j|≤M)
    (ball : ℤ→ℕ→Finset ℤ) (hball : ∀ x k y, y∈ball x k ↔ dist y x≤D*k)
    (hann : ∀ l : ℝ, (r:ℝ)/(2^(n+1)*2)≤l → l≤(2^(n+1)*2)*(r:ℝ) →
      γ*R≤l ∧ τ₀*l≤(⌊l/(32*D)⌋₊:ℝ) ∧ D*⌊l/(32*D)⌋₊≤l/4)
    (houter : ∀ l : ℝ, a*r≤l → γ*R≤l ∧ τ₀*l≤(⌊τ*l⌋₊:ℝ) ∧ D*⌊τ*l⌋₊≤l/4)
    (H : LineContactCase G rule D rA r (2^(n+1)*2) C₀ E₀ c k₁ k)
    (hgood : LineExteriorGood G rule h D rA ξ γ τ₀ R)
    (hlow : ∃ᶠ t : ℕ in atTop, G.average rule t k<u) : False := by
  have hr0 : 0<(r:ℝ) := by exact_mod_cast hr
  have hD0 : 0<D := by linarith only [hD]
  have hAb : 2≤rA := by linarith only [hA,hC₁]
  let qA := slopeBody (slopeHull q n) δ rA
  have hqm' : qMinus∈qA := closed_body.frontier_subset hqm
  have hqp' : qPlus∈qA := closed_body.frontier_subset hqp
  have hlow_list : ∀ i≤n, h (q i)≤b := fun i hi => (hlist.low i hi).2
  have hHull := G.line_hull_shell rule hdist H.W (H.both=true) hD0 hmove hAb hr0 hsizeHull
    hbc hδ hδ' hgapHull hlist hq hqm' hqp' H.nonneg ball hball H.annularContact (by
      intro x hx hband i hi
      have hl : (r:ℝ)/(2^(n+1)*2)≤|(x:ℝ)| := by
        apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^(n+1)*2)).mpr
        simpa [DiscreteBand,Real.norm_eq_abs,mul_comm] using hband.1
      have hh : |(x:ℝ)|≤(2^(n+1)*2)*(r:ℝ) := by simpa [DiscreteBand,Real.norm_eq_abs] using hband.2
      obtain ⟨h₁,h₂,h₃⟩ := hann _ hl hh
      let t := ⌊|(x:ℝ)|/(32*D)⌋₊
      have hpos : 0<t := by
        have h : 1≤|(x:ℝ)|/(32*D) := (le_div_iff₀ (by positivity : 0<32*D)).mpr (by linarith only [hD,hsizeHull.trans hl])
        have hh : 1≤t := Nat.le_floor (by simpa using h)
        omega
      have hqt : |q i|≤rA := by simpa [Real.norm_eq_abs] using hq i hi
      have htest := (abs_le.mp (hgood x (q i) t hqt h₁ h₂ h₃ hpos)).2
      have havg : (G.tilt (fun z : ℤ => q i*(z:ℝ))).average rule t x≤(b+c)/2 := by linarith only [htest,hξ₁,hlow_list i hi]
      exact (div_le_iff₀ (show (0:ℝ)<t by exact_mod_cast hpos)).mp havg)
  have hRk : k≤(r:ℤ) := by exact_mod_cast (show (k:ℝ)≤r by linarith only [hkr,hD])
  have hnotPlus : ¬ (|qPlus|≤C₁ ∧ h qPlus≤b) := fun hh => Set.disjoint_left.mp hterminal hh hqp
  have hposH : h qPlus>b := by
    rw [← zero_add qPlus]
    apply line_positive_endpoint h 0 b C₁ δ hr hδ hp (W := H.W (r:ℤ))
    · have hh := H.radial (r:ℤ) (Or.inr hRk) (by simp [abs_of_nonneg (by positivity : 0≤(r:ℝ))])
      simp only [Int.cast_natCast,abs_of_nonneg (by positivity : 0≤(r:ℝ))] at hh
      linarith only [hh,mul_le_mul_of_nonneg_left hE hC₀.le,mul_le_mul_of_nonneg_right hC hr0.le]
    · have hh := hHull (r:ℤ) (Or.inr (by positivity)) (by simp) (by simp; linarith)
      simpa [lineSupport,abs_of_nonneg (by positivity : 0≤(r:ℝ))] using hh
    · simpa using hnotPlus
  have hnegH : H.both=true → h qMinus>b := by
    intro hboth
    rw [← zero_add qMinus]
    apply line_negative_endpoint h 0 b C₁ δ hr hδ hm' (W := H.W (-(r:ℤ)))
    · have hh := H.radial (-(r:ℤ)) (Or.inl hboth) (by simp [abs_of_nonneg (by positivity : 0≤(r:ℝ))])
      simp only [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (by positivity : 0≤(r:ℝ))] at hh
      linarith only [hh,mul_le_mul_of_nonneg_left hE hC₀.le,mul_le_mul_of_nonneg_right hC hr0.le]
    · have hh := hHull (-(r:ℤ)) (Or.inl hboth) (by simp) (by simp; linarith)
      simpa [lineSupport,hr.ne',abs_of_nonneg (by positivity : 0≤(r:ℝ))] using hh
    · simpa using (show ¬ (|qMinus|≤C₁ ∧ h qMinus≤b) from fun hh => Set.disjoint_left.mp hterminal hh hqm)
  have hnears : ∀ x, ¬ (H.both=false ∧ x<k) → H.both=true ∨ k≤x := by
    intro x hx
    cases h : H.both
    · exact Or.inr (le_of_not_gt (fun hh => hx ⟨h,hh⟩))
    · exact Or.inl rfl
  have hsupport_upper (x : ℤ) : lineSupport qMinus qPlus x≤rA*|(x:ℝ)| := by
    unfold lineSupport
    split_ifs with h
    · rw [abs_of_nonneg (by exact_mod_cast h)]
      exact mul_le_mul_of_nonneg_right hp' (by exact_mod_cast h)
    · rw [abs_of_nonpos (by exact_mod_cast (le_of_not_ge h))]
      linarith only [mul_le_mul_of_nonneg_right hm (show 0≤ -(x:ℝ) by exact_mod_cast (by omega : 0≤ -x))]
  obtain ⟨F,hF⟩ := G.line_barrier_application rule H.W H.L (H.both=false) hδ hr0 ha hτ hD0 hM
    hk hkr hsize hkfar htau hshort hgap hm' hp hdist hmove hpay H.nonneg
    (fun x hx => H.admits x (by rcases hx with h|h; exact hnears x (fun h' => h h'.1); exact Or.inr h))
    (by
      intro x hx hside hxl hxh
      have hs := hnears x hside
      have hh := hHull x (hs.imp_right (fun h => (by omega : 0≤x))) (by linarith only [hr0,hxl]) (by linarith only [hxh,hkr,show (1:ℝ) ≤ k by exact_mod_cast hk])
      linarith only [hh,mul_pos hδ hr0,mul_le_mul_of_nonneg_left hxl (show 0≤δ by positivity)])
    (by
      intro x hx hinner hside
      have hx' : |(x:ℝ)|≤r := hinner.le.trans (by simpa using mul_le_mul_of_nonneg_right ha' hr0.le)
      exact line_inner_height hC₀ hδ hr0 ha' ha'' hε hinner (H.radial x (hnears x hside) hx') hm' hp)
    (by
      intro x hx hfirst
      apply H.inner x hx
      rcases hfirst with h|⟨h₁,h₂⟩
      · exact Or.inl h
      · exact Or.inr ⟨h₁,by linarith only [h₂,h₁,mul_le_of_le_one_left hr0.le (show δ≤1 by linarith only [hδ']),hsupport_upper x,mul_le_mul_of_nonneg_left h₁ (show 0≤rA by linarith only [hAb])]⟩)
    (by
      intro x hx hfirst y hy
      apply H.closure x hx _ y hy
      rcases hfirst with h|⟨h₁,h₂⟩
      · exact Or.inl h
      · exact Or.inr ⟨h₁,by linarith only [h₂,h₁,mul_le_of_le_one_left hr0.le (show δ≤1 by linarith only [hδ']),hsupport_upper x,mul_le_mul_of_nonneg_left h₁ (show 0≤rA by linarith only [hAb])]⟩)
    (by
      intro x hx hfar hside
      obtain ⟨h₁,h₂,h₃⟩ := houter _ hfar
      let t := ⌊τ*|(x:ℝ)|⌋₊
      have ht : 0<t := by have h := hsize.trans (mul_le_mul_of_nonneg_left hfar hτ.le); have hh : 1≤t := Nat.le_floor (by simpa using h); omega
      let qx := if 0≤x then qPlus else qMinus
      have hqx : |qx|≤rA := by dsimp [qx]; split_ifs; exact abs_le.mpr ⟨by linarith only [hAb,hδ,hm',hp],hp'⟩; exact abs_le.mpr ⟨hm,by linarith only [hAb,hδ,hm',hp]⟩
      have hqhigh : b<h qx := by
        dsimp [qx]
        split_ifs with hx0
        · exact hposH
        · exact hnegH (by rcases hnears x hside with h|h; exact h; exact (hx0 (by omega)).elim)
      have htest := (abs_le.mp (hgood x qx t hqx h₁ h₂ h₃ ht)).1
      have habg : k₂≤(G.tilt (fun z : ℤ => qx*(z:ℝ))).average rule t x := by linarith only [htest,hqhigh,hξ₂]
      exact (le_div_iff₀ (show (0:ℝ)<t by exact_mod_cast ht)).mp habg)
  have he : G.tilt (fun _ => 0)=G := by cases G; simp [Game.tilt]
  exact G.support_barrier_excludes_low rule (fun _ => 0) F k hu hF (by simpa only [he] using hlow)

end
end FiniteRange.Games
