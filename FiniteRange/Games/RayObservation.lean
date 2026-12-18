import FiniteRange.Games.ContactStationary
import FiniteRange.Games.MoveLattice
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt

/-! H4: the smoothed norm and tangent test used to turn a contact into
large horizon observations near prescribed points along a ray. -/

open scoped RealInnerProductSpace

namespace FiniteRange.Games

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def smoothNorm (a : ℝ) (z : E) : ℝ := Real.sqrt (‖z‖^2+a^2)

theorem smoothNorm_pos {a : ℝ} (ha : 0 < a) (z : E) : 0 < smoothNorm a z :=
  Real.sqrt_pos_of_pos (by positivity)

theorem smoothNorm_sq (a : ℝ) (z : E) : smoothNorm a z ^ 2 = ‖z‖^2+a^2 :=
  Real.sq_sqrt (by positivity)

theorem norm_le_smoothNorm {a : ℝ} (ha : 0 < a) (z : E) : ‖z‖ ≤ smoothNorm a z := by
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos (norm_nonneg z) (smoothNorm_pos ha z))
  nlinarith [smoothNorm_sq a z]

theorem smoothNorm_radius_le {a : ℝ} (ha : 0 < a) (z : E) : a ≤ smoothNorm a z := by
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) (add_pos ha (smoothNorm_pos ha z))
  nlinarith [smoothNorm_sq a z,sq_nonneg ‖z‖]

theorem smoothNorm_tangent {a : ℝ} (ha : 0 < a) (z v : E) :
    smoothNorm a (z+v) - smoothNorm a z - (smoothNorm a z)⁻¹*⟪z,v⟫ ≤
      ‖v‖^2/(2*smoothNorm a z) := by
  have hp := smoothNorm_pos ha z
  have hs := smoothNorm_sq a z
  have ht := smoothNorm_sq a (z+v)
  have hnorm : ‖z+v‖^2 = ‖z‖^2+2*⟪z,v⟫+‖v‖^2 := norm_add_sq_real _ _
  have hquad : 2*smoothNorm a z*(smoothNorm a (z+v)-smoothNorm a z) ≤ 2*⟪z,v⟫+‖v‖^2 := by
    nlinarith [sq_nonneg (smoothNorm a (z+v)-smoothNorm a z)]
  apply (le_div_iff₀ (by positivity : 0 < 2*smoothNorm a z)).mpr
  have he : (smoothNorm a (z+v)-smoothNorm a z-(smoothNorm a z)⁻¹*⟪z,v⟫)*
      (2*smoothNorm a z) = 2*smoothNorm a z*(smoothNorm a (z+v)-smoothNorm a z)-2*⟪z,v⟫ := by
    field_simp [hp.ne']
  rw [he]
  linarith

def rayPhi (center : E) (k a : ℝ) (z : E) : ℝ :=
  ⟪center,z⟫-k*smoothNorm a z

def raySlope (center : E) (k a : ℝ) (z : E) : E :=
  center-(k/smoothNorm a z) • z

theorem raySlope_mem_ball {center : E} {a k : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (z : E) :
    ‖raySlope center k a z-center‖ ≤ k := by
  rw [raySlope,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hk (smoothNorm_pos ha z).le),div_mul_eq_mul_div]
  exact (div_le_iff₀ (smoothNorm_pos ha z)).mpr
    (mul_le_mul_of_nonneg_left (norm_le_smoothNorm ha z) hk)

theorem rayPhi_tangent {center : E} {a k : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (z v : E) :
    -(k*‖v‖^2/(2*a)) ≤ rayPhi center k a (z+v)-rayPhi center k a z-⟪raySlope center k a z,v⟫ := by
  have ht := smoothNorm_tangent ha z v
  have hden := mul_le_mul_of_nonneg_left (smoothNorm_radius_le ha z) (by norm_num : 0 ≤ (2:ℝ))
  have hbound : ‖v‖^2/(2*smoothNorm a z) ≤ ‖v‖^2/(2*a) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
  have hineq := mul_le_mul_of_nonneg_left (ht.trans hbound) hk
  unfold rayPhi raySlope
  simp only [inner_add_right,inner_sub_left,real_inner_smul_left]
  simp only [div_eq_mul_inv] at hineq ⊢
  nlinarith

variable {d : ℕ}

theorem embed_sub (x y : Site d) : embed (x-y) = embed x-embed y := by
  have h := embed_add (x-y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem linearPotential_add (p q : Space d) (x : Site d) :
    linearPotential (p+q) x = linearPotential p x+linearPotential q x := by
  change ⟪p+q,embed x⟫ = ⟪p,embed x⟫+⟪q,embed x⟫
  exact inner_add_left _ _ _

theorem linearPotential_smul (a : ℝ) (p : Space d) (x : Site d) :
    linearPotential (a • p) x = a*linearPotential p x := by
  change ⟪a • p,embed x⟫ = a*⟪p,embed x⟫
  exact real_inner_smul_left _ _ _

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
/-- A one-sided version of the contact plane comparison. -/
theorem contact_tilt_lower {X : Type*} [PseudoMetricSpace X] (G : Game X I J) (rule : Rule) {D : ℝ}
    (hD : ∀ x i j, dist (G.next x i j) x ≤ D) (ell f : X → ℝ)
    (n : ℕ) (x : X) (c error : ℝ)
    (hc : (G.S rule)^[n] f x ≤ f x-c*n)
    (hlocal : ∀ z, dist z x ≤ D*n → f x-ell x-error ≤ f z-ell z) :
    c*n-error ≤ (G.tilt ell).total rule n x := by
  have hcmp := G.S_iterate_local_le rule hD
    (f := fun z => ell z + (f x-ell x-error)) (g := f) n x
    (fun z hz => by linarith [hlocal z hz])
  rw [G.S_iterate_add_const,G.dual_iterate_affine rule ell n x] at hcmp
  linarith

/-- Linear potential on a general projected additive lattice. -/
def projectedPotential {X : Type*} [AddCommGroup X] (pos : X →+ E) (p : E) : X →+ ℝ where
  toFun x := ⟪p,pos x⟫
  map_zero' := by rw [map_zero,inner_zero_right]
  map_add' x y := by rw [map_add,inner_add_right]

theorem projectedPotential_add {X : Type*} [AddCommGroup X] (pos : X →+ E) (p q : E) (x : X) :
    projectedPotential pos (p+q) x=projectedPotential pos p x+projectedPotential pos q x :=
  inner_add_left _ _ _

theorem projectedPotential_smul {X : Type*} [AddCommGroup X] (pos : X →+ E) (a : ℝ) (p : E) (x : X) :
    projectedPotential pos (a • p) x=a*projectedPotential pos p x := real_inner_smul_left _ _ _

/-- H4 deterministic observation at one radius. The minimization is over
the actual finite lattice ball, and both time tests have integer ages. -/
theorem projected_ray_contact_observation {X : Type*} [AddCommGroup X] [MetricSpace X]
    (pos : X →+ E) (hdist : ∀ x y, dist x y=‖pos x-pos y‖)
    (hfinite : ∀ x R, {z : X | dist z x≤R}.Finite)
    (G : Game X I J) (rule : Rule) {D : ℝ}
    (hD₀ : 0 < D) (hD : ∀ x i j, dist (G.next x i j) x ≤ D)
    {b δ β c R L : ℝ} {T h : ℕ} {p e : E} {y : X} {W : X → ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hδ₁ : δ < 1) (hT : 0 < T) (hh : 0 < h)
    (hhT : h ≤ T) (he : ‖e‖=1) (hL : 0 < L) (hLR : L+D*T ≤ R)
    (hcut : b*δ*(L+T) < R)
    (hgap : b*D^2*(h:ℝ)^2/(2*δ*T) < β*h)
    (hcontact : G.IsContact rule D (projectedPotential pos p)
      (projectedPotential pos (p+(b*δ) • e)) (2*b*δ) c R y W)
    (hshort : ∀ x : X, dist x y ≤ L → ∀ ξ : E,
      ‖ξ-(p+b • e)‖ ≤ b-b*δ →
      (G.tilt (projectedPotential pos ξ)).total rule h x ≤ (c-β)*h) :
    ∃ x : X, L-D*h < dist x y ∧ dist x y ≤ L ∧
      dist x y-⟪e,pos (x-y)⟫ ≤ δ*(4*dist x y+T) ∧
      c*T-(3*(b*δ)*(dist x y+D*T)+(b*δ)*(dist x y+T)) ≤
        (G.tilt (projectedPotential pos p)).total rule T x := by
  let u := b*δ
  let a := δ*(T:ℝ)
  let k := b-u
  have hu : 0 < u := mul_pos hb hδ
  have ha : 0 < a := mul_pos hδ (by exact_mod_cast hT)
  have hk : 0 ≤ k := by dsimp [k,u]; nlinarith
  have hkb : k ≤ b := by dsimp [k]; linarith
  have hR : L ≤ R := by nlinarith [show 0 ≤ D*(T:ℝ) by positivity]
  let off := fun x : X => pos (x-y)
  have hoff (x : X) : ‖off x‖ = dist x y := by
    dsimp [off]
    rw [map_sub,hdist]
  have hbase (x : X) (hx : dist x y ≤ R) : -(3*u*dist x y) ≤ W x := by
    have hc := hcontact.2.1 x hx
    simp only [projectedPotential_add,projectedPotential_smul] at hc
    have hinner := (abs_le.mp (abs_real_inner_le_norm e (off x))).1
    rw [he,one_mul,hoff] at hinner
    have heq : ⟪e,off x⟫ = projectedPotential pos e x-projectedPotential pos e y := by
      change projectedPotential pos e (x-y) = _
      exact map_sub _ _ _
    rw [heq] at hinner
    dsimp [u] at *
    nlinarith [mul_le_mul_of_nonneg_left hinner (show 0 ≤ b*δ by positivity)]
  let φ := rayPhi (b • e) k a
  let ball := (hfinite y L).toFinset
  have hball (x : X) : x ∈ ball ↔ dist x y ≤ L :=
    (hfinite y L).mem_toFinset
  have hy : y ∈ ball := (hball y).mpr (by rw [dist_self]; exact hL.le)
  obtain ⟨x,hmem,hmin⟩ := Finset.exists_min_image ball (fun x => W x-φ (off x)) ⟨y,hy⟩
  have hx : dist x y ≤ L := (hball x).mp hmem
  have hφ0 : φ (off y) = -(k*a) := by
    have hz : off y=0 := by
      dsimp [off]
      rw [sub_self,map_zero]
    rw [hz]
    simp [φ,rayPhi,smoothNorm,Real.sqrt_sq,ha.le]
  have hWmin : W x-φ (off x) ≤ k*a := by
    have h := hmin y hy
    rw [hcontact.1,hφ0] at h
    linarith
  have hupper : W x ≤ b*(⟪e,off x⟫-dist x y)+u*(dist x y+T) := by
    have hn := norm_le_smoothNorm ha (off x)
    rw [hoff] at hn
    have hmul := mul_le_mul_of_nonneg_left hn hk
    have hka : k*a ≤ u*T := by
      dsimp [a,u]
      nlinarith [mul_le_mul_of_nonneg_right hkb ha.le]
    change W x-(⟪b • e,off x⟫-k*smoothNorm a (off x)) ≤ k*a at hWmin
    rw [real_inner_smul_left] at hWmin
    dsimp [k] at *
    nlinarith
  have hinner := real_inner_le_norm e (off x)
  rw [he,one_mul,hoff] at hinner
  have hWupper : W x ≤ u*(dist x y+T) := by nlinarith
  have hWx : W x < R := by
    have h := mul_le_mul_of_nonneg_left (add_le_add_left hx (T:ℝ)) hu.le
    dsimp [u] at *
    linarith
  have hnear : L-D*h < dist x y := by
    by_contra! hfar
    let ξ := p+raySlope (b • e) k a (off x)
    have hξ : ‖ξ-(p+b • e)‖ ≤ b-b*δ := by
      dsimp [ξ,k,u]
      rw [add_sub_add_left_eq_sub]
      exact raySlope_mem_ball ha hk (off x)
    have hlow := hshort x hx ξ hξ
    have hfit : dist x y+D*h ≤ R := by
      have h := mul_le_mul_of_nonneg_left (show (h:ℝ) ≤ T by exact_mod_cast hhT) hD₀.le
      linarith
    have hc := hcontact.2.2 x h hh hfit hWx
    have hlocal (z : X) (hz : dist z x ≤ D*h) :
        (projectedPotential pos p x+W x)-projectedPotential pos ξ x-b*D^2*(h:ℝ)^2/(2*δ*T) ≤
        (projectedPotential pos p z+W z)-projectedPotential pos ξ z := by
      have hzball : z ∈ ball := (hball z).mpr (by linarith [dist_triangle z x y])
      have hmin' := hmin z hzball
      have hshift : off z = off x+pos (z-x) := by
        change pos (z-y) = pos (x-y)+pos (z-x)
        rw [← map_add]
        congr 1
        abel
      have hφ := rayPhi_tangent (center := b • e) ha hk (off x) (pos (z-x))
      rw [← hshift] at hφ
      have hnorm : ‖pos (z-x)‖ ≤ D*h := by
        rwa [map_sub,← hdist]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hmul : k*‖pos (z-x)‖^2 ≤ b*D^2*(h:ℝ)^2 := by
        calc
          _ ≤ k*(D*h)^2 := mul_le_mul_of_nonneg_left hsq hk
          _ ≤ b*(D*h)^2 := mul_le_mul_of_nonneg_right hkb (sq_nonneg _)
          _ = _ := by ring
      have herr := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 2*a)
      have hslope : projectedPotential pos ξ z-projectedPotential pos ξ x =
        projectedPotential pos p z-projectedPotential pos p x+⟪raySlope (b • e) k a (off x),pos (z-x)⟫ := by
        simp only [ξ,projectedPotential_add]
        rw [show ⟪raySlope (b • e) k a (off x),pos (z-x)⟫ =
          projectedPotential pos (raySlope (b • e) k a (off x)) (z-x) from rfl, map_sub]
        ring
      change W x-φ (off x) ≤ W z-φ (off z) at hmin'
      change -(k*‖pos (z-x)‖^2/(2*a)) ≤ φ (off z)-φ (off x)-
        ⟪raySlope (b • e) k a (off x),pos (z-x)⟫ at hφ
      dsimp [a] at herr
      rw [show 2*(δ*(T:ℝ)) = 2*δ*T by ring] at herr hφ
      linarith
    have hlower := contact_tilt_lower G rule hD (projectedPotential pos ξ)
      (fun z => projectedPotential pos p z+W z) h x c (b*D^2*(h:ℝ)^2/(2*δ*T)) hc hlocal
    nlinarith
  have halign : dist x y-⟪e,off x⟫ ≤ δ*(4*dist x y+T) := by
    have hl := hbase x (hx.trans hR)
    apply le_of_mul_le_mul_left _ hb
    dsimp [u] at *
    nlinarith
  have hfit : dist x y+D*T ≤ R := by linarith
  have hc := hcontact.2.2 x T hT hfit hWx
  have hlocal (z : X) (hz : dist z x ≤ D*T) :
      (projectedPotential pos p x+W x)-projectedPotential pos p x-
        (3*u*(dist x y+D*T)+u*(dist x y+T)) ≤
        (projectedPotential pos p z+W z)-projectedPotential pos p z := by
    have hzy : dist z y ≤ dist x y+D*T := by linarith [dist_triangle z x y]
    have hl := hbase z (hzy.trans hfit)
    have hm := mul_le_mul_of_nonneg_left hzy (by positivity : 0 ≤ 3*u)
    linarith
  exact ⟨x,hnear,hx,halign,contact_tilt_lower G rule hD (projectedPotential pos p)
    (fun z => projectedPotential pos p z+W z) T x c
    (3*u*(dist x y+D*T)+u*(dist x y+T)) hc hlocal⟩

local instance (priority := 2000) rayObservationMetric : MetricSpace (Site d) := euclideanMetric d
local instance (priority := 2000) rayObservationPseudoMetric : PseudoMetricSpace (Site d) := (euclideanMetric d).toPseudoMetricSpace
local instance (priority := 2000) rayObservationDist : Dist (Site d) := (euclideanMetric d).toPseudoMetricSpace.toDist

/-- Ambient lattice specialization of the projected ray observation. -/
theorem ray_contact_observation (G : Game (Site d) I J) (rule : Rule) {D : ℝ}
    (hD₀ : 0 < D) (hD : ∀ x i j, dist (G.next x i j) x ≤ D)
    {b δ β c R L : ℝ} {T h : ℕ} {p e : Space d} {y : Site d} {W : Site d → ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hδ₁ : δ < 1) (hT : 0 < T) (hh : 0 < h)
    (hhT : h ≤ T) (he : ‖e‖=1) (hL : 0 < L) (hLR : L+D*T ≤ R)
    (hcut : b*δ*(L+T) < R)
    (hgap : b*D^2*(h:ℝ)^2/(2*δ*T) < β*h)
    (hcontact : G.IsContact rule D (linearPotential p)
      (linearPotential (p+(b*δ) • e)) (2*b*δ) c R y W)
    (hshort : ∀ x : Site d, dist x y ≤ L → ∀ ξ : Space d,
      ‖ξ-(p+b • e)‖ ≤ b-b*δ →
      (G.tilt (linearPotential ξ)).total rule h x ≤ (c-β)*h) :
    ∃ x : Site d, L-D*h < dist x y ∧ dist x y ≤ L ∧
      dist x y-⟪e,embed (x-y)⟫ ≤ δ*(4*dist x y+T) ∧
      c*T-(3*(b*δ)*(dist x y+D*T)+(b*δ)*(dist x y+T)) ≤
        (G.tilt (linearPotential p)).total rule T x := by
  have hdist (x y : Site d) : dist x y=‖siteEmbedHom d x-siteEmbedHom d y‖ := by
    change dist (embed x) (embed y)=‖embed x-embed y‖
    rw [dist_eq_norm]
  have heq (p : Space d) : projectedPotential (siteEmbedHom d) p=linearPotential p := by
    ext x
    rfl
  have hc := hcontact
  simp_rw [← heq] at hc hshort
  obtain ⟨x,hx,hx',ha,hl⟩ := projected_ray_contact_observation (siteEmbedHom d) hdist
    lattice_finite_ball G rule hD₀ hD hb hδ hδ₁ hT hh hhT he hL hLR hcut hgap hc hshort
  rw [heq] at hl
  exact ⟨x,hx,hx',ha,hl⟩

end
end FiniteRange.Games
