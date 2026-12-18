import FiniteRange.Games.Assembly.EscapeScales
import FiniteRange.Games.Assembly.BoundaryContactApplication
import FiniteRange.Games.Assembly.BoundaryRecordModulus
import FiniteRange.Games.Assembly.ProjectedMean

/-! H9. Actual escape contact selection: first select the maximizer
at the intermediate drift, choose its successful ring, then take
the second maximizer at the lower drift. Truncation of the maximizing
age supplies the ordered height modulus. -/
open Filter Set Real MeasureTheory FiniteRange.Shared
open scoped RealInnerProductSpace
namespace FiniteRange.Games.TranslateModel
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d)
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [IsProbabilityMeasure μ] in
theorem escape_boundary_contact (pos : X→+E) (_hdist : ∀ x y, dist x y=‖pos x-pos y‖)
    (p : E) (K : Set X) {M b c drift e : ℝ}
    (hM : 0≤M) (hbc : b<c) (hcd : c<drift) (hde : drift<e) :
    ∃ α>0, ∀ᶠ j : ℝ in atTop, ∀ C≥0, ∃ L₀ : ℝ, ∀ᶠ N : ℕ in atTop,
      ∀ L≥L₀, L≤log N/4 →
      ∀ (ω : Ω) (x₀ : X) (F : Finset (X→+ℝ)),
      projectedPotential pos p∈F → dist x₀ 0≤N →
      (∀ x i j, |((m.game ω).tilt (projectedPotential pos p)).reward x i j|≤M) →
      e<m.mean (projectedPotential pos p) N x₀ ω →
      m.Rings F (b+1/j) j N L ω →
      (∀ R : ℝ, N*exp (-2*L)≤R → ∀ z x : X, dist z 0≤exp (3*L)*R →
        dist x z≤R → x-z∈K → ∀ t : ℕ, α*R≤t → (t:ℝ)≤R →
        m.mean (projectedPotential pos p) t z ω≤m.mean (projectedPotential pos p) t x ω+
          1/(2*j)+C*dist z x/t) →
      ∃ (y : X) (R : ℝ) (z : X) (W : X→ℝ),
        dist y 0≤2*(N*exp (L/2)) ∧
        R∈Icc (N*exp (-L)) (N*exp (-L/2)) ∧
        m.RingSuccess F (b+1/j) j R y ω ∧
        dist z y≤16*m.D*(R/j) ∧
        BoundaryContact (m.game ω) m.rule pos p z W c (α*R) ∧
        ∀ x, dist x z≤R → x-z∈K → W x≤R/j+(C+(M+|c|)/m.D)*dist x z := by
  let D := m.D
  let B := M+|c|
  let B₁ := M+|drift|
  let η := e-drift
  let ζ := drift-c
  let β := ζ/(16*D)
  have hβ : 0<β := div_pos (sub_pos.mpr hcd) (mul_pos (by norm_num) m.pos)
  obtain ⟨α,hα,hj⟩ := choose_escape_scales (D:=D) (B:=B) (B₁:=B₁) (η:=η) (ζ:=ζ) (gap:=c-b)
    m.one_le (add_nonneg hM (abs_nonneg _)) (add_nonneg hM (abs_nonneg _))
    (sub_pos.mpr hde) (sub_pos.mpr hcd) (sub_pos.mpr hbc)
  refine ⟨α,hα,?_⟩
  filter_upwards [hj] with j hj
  intro C hC
  obtain ⟨hj,hgap,L₀,hL₀,hN⟩ := hj
  refine ⟨L₀,?_⟩
  filter_upwards [hN] with N hN
  intro L hL hL' ω x₀ F hF hx₀ hpay hhigh hRings hspatial
  obtain ⟨hN0,hcenter,hscale⟩ := hN L hL hL'
  let P := projectedPotential pos p
  let G := (m.game ω).tilt P
  let ball := fun (x : X) (t : ℕ) => (m.finite x (D*t)).toFinset
  have hball : ∀ x t z, z∈ball x t ↔ dist z x≤D*t := by
    intro x t z
    exact (m.finite x (D*t)).mem_toFinset
  have hmove : ∀ x i j, dist (G.next x i j) x≤D := m.jump
  have hNpos : 0<(N:ℝ) := by exact_mod_cast hN0
  have hfirst : η*(N:ℝ)/2<G.total m.rule N x₀-drift*N := by
    have h := (lt_div_iff₀ hNpos).mp (show e<G.average m.rule N x₀ from hhigh)
    have hh := mul_pos (sub_pos.mpr hde) hNpos
    dsimp [η]
    nlinarith only [h,hh]
  obtain ⟨y,hy,hyheight,hymax,hyt⟩ :=
    G.high_record_center m.rule m.pos hmove hM hpay N x₀ (ball x₀ N) (hball x₀ N) hfirst
  have hy0 : dist y 0≤(D+1)*(N:ℝ) := by
    have hh := dist_triangle y x₀ 0
    nlinarith only [hh,hy,hx₀]
  have hyRings : dist y 0≤2*((N:ℝ)*exp (L/2)) := hy0.trans hcenter
  obtain ⟨R,hR,hRing⟩ := hRings y hyRings
  let S := hscale R hR
  have hR0 : 0<R := S.pos
  have hj0 : 0<j := by linarith only [hj]
  have hD0 : 0<D := m.pos
  let n := ⌊R/(4*D)⌋₊
  let T := ⌈R/j⌉₊
  have hnmin : R/(8*D)≤(n:ℝ) := by
    have hR2 : 2≤R/(4*D) := (le_div_iff₀ (show 0<4*D by positivity)).mpr
      (by linarith only [S.large])
    have hfloor : R/(4*D)<(n:ℝ)+1 := Nat.lt_floor_add_one _
    have heq : R/(8*D)=R/(4*D)/2 := by ring
    rw [heq]
    linarith only [hR2,hfloor]
  have hn0 : 0<n := by
    exact_mod_cast (show 0<(n:ℝ) from (by positivity : 0<R/(8*D)).trans_le hnmin)
  have hnmax : D*(n:ℝ)≤R/4 := by
    have hh := (le_div_iff₀ (show 0<4*D by positivity)).mp
      (Nat.floor_le (by positivity : 0≤R/(4*D)))
    nlinarith only [hh]
  have hT₁ : R/j≤(T:ℝ) := Nat.le_ceil _
  have hT₂ : (T:ℝ)≤2*(R/j) := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0≤R/j)
    linarith only [hh,S.lower]
  have hTpos : 0<T := by exact_mod_cast (show 0<(T:ℝ) by linarith only [hT₁,S.lower])
  have hTreal : 0<(T:ℝ) := by exact_mod_cast hTpos
  have hyhigh := hyt n hn0 S.firstAge
  have hsecond : β*R<G.total m.rule n y-c*n := by
    have hζ : 0<ζ := sub_pos.mpr hcd
    have hmul := mul_le_mul_of_nonneg_left hnmin hζ.le
    have hstrict : β*R<ζ*(R/(8*D)) := by
      have he : ζ*(R/(8*D))=2*(β*R) := by dsimp [β]; field_simp [hD0.ne']; ring
      rw [he]
      linarith only [mul_pos hβ S.pos]
    dsimp [ζ] at hmul hstrict
    linarith only [hmul,hstrict,hyhigh]
  obtain ⟨z,hz,hzy,hZheight,hZmax,W,hW0,hWpos,hW, hAge⟩ :=
    G.ring_record_center m.rule m.one_le hmove hM hpay (show b+1/j<c by linarith only [hgap])
      S.lower hα n T y (ball y n) (hball y n) hnmax hT₁ hT₂ S.ringAge S.cutoff hsecond (by
      intro x hx hx' hfit
      have hh := hRing P hF T hT₁ x hx hx' hfit
      exact (div_le_iff₀ hTreal).mp hh)
  have hWfun : W=(fun x => G.recordHeight m.rule D c n y z-G.recordHeight m.rule D c n y x) := funext hW
  have hcontact : BoundaryContact (m.game ω) m.rule pos p z W c (α*R) := by
    rw [hWfun]
    exact record_boundary_contact (m.game ω) m.rule pos p y z n m.jump hZmax
      (fun x t ht ht' hW' => hAge x t ht ht' (by rw [hW]; exact hW'))
  have hz0 : dist z 0≤(D+2)*(N:ℝ) := by
    have hh := dist_triangle z y 0
    have hh' := hzy.trans hnmax
    nlinarith only [hh,hh',hy0,S.upper,hNpos]
  have hzWindow := hz0.trans S.siteWindow
  let l := G.recordAge m.rule D c n y z
  have hlmax : l≤n := G.recordAge_le m.rule D c n y z
  have hlR : (l:ℝ)≤R := by
    have hh : (l:ℝ)≤n := by exact_mod_cast hlmax
    have hDn := mul_le_mul_of_nonneg_right m.one_le (Nat.cast_nonneg (α:=ℝ) n)
    nlinarith only [hh,hDn,hnmax,S.pos]
  have hlmin : α*R≤(l:ℝ) := by
    have htotal := (abs_le.mp (G.total_bound m.rule hpay l z)).2
    have hcl := mul_le_mul_of_nonneg_right (neg_le_abs c) (Nat.cast_nonneg (α:=ℝ) l)
    change β*R<G.total m.rule l z-c*l at hZheight
    by_contra! hl
    have hh := mul_le_mul_of_nonneg_left hl.le (show 0≤B by dsimp [B]; positivity)
    have hh' := mul_pos hα S.pos
    dsimp [B] at hh
    -- The height would be below B*αR, contradicting the cutoff budget.
    have hcut := S.cutoff
    dsimp [B] at hcut
    nlinarith only [htotal,hcl,hZheight,hh,hh',hcut]
  have hlpos : 0<(l:ℝ) := (mul_pos hα S.pos).trans_le hlmin
  refine ⟨y,R,z,W,hyRings,hR,hRing,hz.le,hcontact,fun x hx hK => ?_⟩
  have hcmp := hspatial R S.window z x hzWindow hx hK l hlmin hlR
  have hcmp' : G.total m.rule l z-G.total m.rule l x≤R/(2*j)+C*dist x z := by
    have hcmp'' : G.average m.rule l z≤G.average m.rule l x+1/(2*j)+C*dist z x/l := hcmp
    have hmul := mul_le_mul_of_nonneg_right (show G.average m.rule l z-G.average m.rule l x≤
      1/(2*j)+C*dist x z/l by rw [dist_comm x z]; linarith only [hcmp'']) hlpos.le
    calc
      _ = (G.average m.rule l z-G.average m.rule l x)*(l:ℝ) := by
        unfold Game.average
        field_simp [hlpos.ne']
      _ ≤ _ := hmul
      _ = (l:ℝ)/(2*j)+C*dist x z := by field_simp [hlpos.ne']
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hlR (by positivity)) le_rfl
  have hmod := G.recordHeight_ordered_modulus m.rule m.pos hM hpay n y z x hcmp'
  rw [← hW x] at hmod
  have hsplit : B*(dist x z/D+1)=B/D*dist x z+B := by ring
  change W x≤R/(2*j)+C*dist x z+B*(dist x z/D+1) at hmod
  rw [hsplit] at hmod
  change W x≤R/j+(C+B/D)*dist x z
  linarith only [hmod,S.error,show R/j=2*(R/(2*j)) by ring]

end
end FiniteRange.Games.TranslateModel
