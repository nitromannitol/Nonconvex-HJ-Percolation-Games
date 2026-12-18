import FiniteRange.Games.Assembly.WitnessBudget
import FiniteRange.Games.Assembly.BoundaryTranslate

/-! H9. Assemble the translated hull, the small vertex ball, the
radial cap and both exterior windows from a single observation. -/
open MeasureTheory Filter Set Real Metric
open scoped RealInnerProductSpace
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E ι : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ} (m : TranslateModel X I J μ d)
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (pos : X →+ E) (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
  (basis : Module.Basis ι ℝ E)

def stepsFor (radial : Prop) : Set X :=
  {x | radial ∨ ∀ i, 0 ≤ basis.coord i (pos x)}

include hdist in
theorem make_witness {p : E} {U V : E → ℝ} {radial : Prop}
    {A B C α b c δ H w N L u ξ τ M : ℝ} {n : ℕ} {q : ℕ → E} {Low : Set E}
    {ω : Ω} {F : Finset (X →+ ℝ)}
    (t : m.Trial pos p b c (w^2) α C N L (stepsFor pos basis radial) F ω)
    (hlist : SlopeList Low 0 δ A q n) (hq : ∀ i ≤ n, ‖q i‖ ≤ A)
    (hF : ∀ i ≤ n, projectedPotential pos (p+q i) ∈ F)
    (hb : ∀ x ∈ slopeBody (slopeHull q n) δ A, ‖x‖ ≤ A)
    (hA : 2 ≤ A) (hB : 0 ≤ B) (hcover : ∀ v : E, ∃ x, ‖pos x-v‖ ≤ B)
    (hc : radial → 1 ≤ C ∧ C+1 ≤ A-1) (hbc : b < c)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (hgap : 4*δ ≤ (c-b)/(128*m.D)) (hH : 2 ≤ H)
    (hw : 2 ≤ w) (hw' : 2*A ≤ w)
    (hw₁ : (2*(16*m.D)+64*m.D+2)*(2^(n+1)*H) ≤ w)
    (hw₂ : 2*(2^(n+1)*H) ≤ w) (hw₃ : 2*(16*m.D) ≤ w^2)
    (hslack : b+1/w^2 ≤ (b+c)/2)
    (hN : 0 ≤ N) (hL : 0 ≤ L)
    (hv : 1 ≤ t.R/w^2)
    (hsize : 64*m.D ≤ (w*(t.R/w^2))/(2^(n+1)*H))
    (hs : 2 ≤ w*(t.R/w^2))
    (hbudget : (A+1)*(2^(n+1)*H)*(w*(t.R/w^2)) ≤ α*(w^2*(t.R/w^2)))
    (hlarge : 4*A*B ≤ w*(t.R/w^2))
    {a : ℝ} (ha : 0 < a) (vertex : E)
    (hshift : A*‖pos t.z-vertex‖ ≤ δ*(w*(t.R/w^2))/4)
    (hnear : ∀ x, ‖pos x-vertex‖ < a*(w*(t.R/w^2)) →
      ‖pos x-pos t.z‖ ≤ w*(t.R/w^2) ∧ t.W x < δ*(w*(t.R/w^2))/4)
    (hstep : 2 ≤ τ*(a*(w*(t.R/w^2))))
    (hf : N*exp (-2*L) ≤ 1*(1*(t.R/w))/2 ∧ ∀ l, 1*(t.R/w) ≤ l →
      4*N*exp (L/2)+l ≤ exp (3*L)*(1*l/2))
    (hf' : N*exp (-2*L) ≤ τ*(a*(t.R/w))/2 ∧ ∀ l, a*(t.R/w) ≤ l →
      4*N*exp (L/2)+l ≤ exp (3*L)*(τ*l/2))
    (he : BoundaryExteriorGood (m.game ω) m.rule pos U V p 0 A ξ (N*exp (-2*L)) (exp (3*L)))
    (hl : m.LateLow pos p u ω) (hpay : ∀ x i j, |m.g ω x i j| ≤ M) :
    Nonempty (m.Witness pos p U V (slopeBody (slopeHull q n) δ A) radial A δ H c u ξ τ M) := by
  have hw₀ : 0 < w := by linarith only [hw]
  have hd := m.pos
  have hR : w^2*(t.R/w^2) = t.R := by field_simp
  have hscale : t.R/w = w*(t.R/w^2) := by field_simp
  rw [hR] at hbudget
  rw [hscale] at hf hf'
  have hJ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=n+1) one_le_two)
    (show 1 ≤ H by linarith only [hH])
  obtain ⟨hcut,hcut'⟩ := boundary_inner_cutoff hA hδ hδ'
    (by linarith only [hs]) hJ hshift hbudget
  have hcenter := TailKind.trial_center hN hL
    ((mul_nonneg hN (exp_pos _).le).trans t.range.1) hw hw₃ t.range.2 t.center
    ((dist_triangle t.z t.y 0).trans (add_le_add_left t.near _))
  rw [hscale] at hcenter
  have hz : dist t.z 0 ≤ 4*N*exp (L/2) := by linarith only [hcenter,hs]
  have ht := m.translated_boundary_hull pos hdist ω p t.y t.z t.W hA hH hv
    (by positivity : 0 ≤ 16*m.D) hbc hδ hδ' hgap hslack hlist hq t.near hw₁ hw₂ hw₃
    hsize hbudget t.contact (by
      intro x k hx hx' hk hd i hi
      rw [hR] at hx'
      exact t.ring _ (hF i hi) k hk x hx hx' hd)
  refine ⟨⟨ω,t.z,t.W,vertex,w*(t.R/w^2),a,α*t.R,N*exp (-2*L),exp (3*L),hs,ha,
    hshift,hnear,hcut,hcut',t.contact,ht,?_,(exp_pos _).le,
    exterior_floor hs (exp_pos _).le hz hf.1 hf.2,hstep,hf'.1,?_,he,hl,hpay⟩⟩
  · intro hr
    apply cap_from_modulus pos hdist hA (hc hr).1 (hc hr).2 hB hδ.le hH hw hw' hv
      hlarge hb hcover _ ht
    intro x hx
    rw [hR] at hx
    exact t.modulus x hx (Or.inl hr)
  · intro l hll
    have hh := vertex_distance_bound (by linarith only [hA] : 1 ≤ A) hδ'
      (by linarith only [hs]) hshift (origin:=pos 0)
    rw [← hdist] at hh
    exact (add_le_add_left (hh.trans hcenter) l).trans (hf'.2 l hll)

end
end FiniteRange.Games.TranslateModel
