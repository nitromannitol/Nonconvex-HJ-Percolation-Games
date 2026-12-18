import FiniteRange.Games.Assembly.WitnessConstruction

/-! H9. Select w first, then the vertex radius, the length exponent,
and a sufficiently large joint observation. The support step length τ
is arbitrary, so it can be fixed after the terminal body is known. -/
open Filter MeasureTheory Real Set Topology
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E ι : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
  (pos : X →+ E) (basis : Module.Basis ι ℝ E)

theorem choose_witness (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    (hcover : CoversSpace pos) {r : TailKind} (hr : m.Prior pos r)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (hd : Dense {q | m.reverse.LowBall (projectedPotential pos q)})
    {p : E} (ha : Active (m.floorLevel pos r) p)
    {b c A δ H : ℝ} {radial : Prop}
    (hs : m.Supply pos p r b c A (stepsFor pos basis radial) radial)
    (hA : 1 ≤ A) (hbc : b < c) (hδ : 0 < δ) (hδ' : δ ≤ 1/8)
    (hgap : 4*δ ≤ (c-b)/(128*m.D)) (hH : 2 ≤ H)
    {n : ℕ} {q : ℕ → E}
    (hlist : SlopeList {x | ‖x‖ ≤ A ∧ m.Low pos b (p+x)} 0 δ (A+1) q n)
    (hq : ∀ i ≤ n, ‖q i‖ ≤ A+1)
    (hb : ∀ x ∈ slopeBody (slopeHull q n) δ (A+1), ‖x‖ ≤ A+1)
    {u ξ τ : ℝ} (hu : m.floorLevel pos r p < u) (hξ : 0 < ξ) (hτ : 0 < τ) :
    Nonempty (m.Witness pos p (m.level pos r) (m.floorLevel pos r)
      (slopeBody (slopeHull q n) δ (A+1)) radial (A+1) δ H c u ξ τ M) := by
  classical
  let Q := (Finset.range (n+1)).image fun i => p+q i
  have hmem (i : ℕ) (hi : i ≤ n) : p+q i ∈ Q :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hp : p ∈ Q := by simpa only [hlist.start,add_zero] using hmem 0 (Nat.zero_le _)
  have hlow (x : E) (hx : x ∈ Q) : m.Low pos b x := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact (hlist.low i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2
  obtain ⟨α,hα,htr⟩ := m.boundary_trial pos hdist hr hM h hd ha hs Q hp hlow
  have hA' : 2 ≤ A+1 := by linarith only [hA]
  have hJ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=n+1) one_le_two)
    (show 1 ≤ H by linarith only [hH])
  have hD := m.pos
  have hh := boundary_mesh_large m.one_le hA' hJ
    (by positivity : 0 ≤ 16*m.D) hα hδ hbc
  obtain ⟨w,⟨hw,hw₁,hw₂,hw₃,hslack,_,_,hmesh⟩,hw',C,hC,hc,htrial⟩ :=
    (hh.and ((eventually_ge_atTop (2*(A+1))).and
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).eventually htr))).exists
  have hw₀ : 0 < w := by linarith only [hw]
  obtain ⟨v,a,ha',hvertex⟩ := boundary_vertex_choice (X:=X) basis radial
    (by linarith only [hA] : 0 ≤ A+1) hC hδ
  obtain ⟨B,hcover⟩ := hcover
  have hB : 0 ≤ B := by
    obtain ⟨x,hx⟩ := hcover 0
    exact (norm_nonneg _).trans hx
  have hpos : ∀ᶠ ν : ℝ in 𝓝[>] (0:ℝ), 0 < ν ∧ ν < 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with ν h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨ν,⟨hν,hν'⟩,hf⟩ := (hpos.and (htrial u hu ξ hξ)).exists
  have ht : Tendsto (fun x : ℝ => w*x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hw₀).mpr tendsto_id
  have ht' := (tendsto_const_mul_atTop_of_pos hτ).mpr
    ((tendsto_const_mul_atTop_of_pos ha').mpr ht)
  have hbudget := r.radius_large hν' hw₀ (hmesh.and ((ht.eventually
    (eventually_ge_atTop (4*(A+1)*B))).and (ht'.eventually (eventually_ge_atTop 2))))
  obtain ⟨N,⟨ω,⟨t⟩,he,hlo,hpay⟩,hR,hfit,hfit',hL⟩ :=
    (hf.and_eventually (hbudget.and ((r.outer_fit hν hw₀ one_pos one_pos).and
      ((r.outer_fit hν hw₀ ha' hτ).and
        ((r.length_top hν).eventually (eventually_ge_atTop 0)))))).exists
  obtain ⟨⟨hv,hsize,hscale,hcut,hsmall⟩,hlarge,hstep⟩ := hR t.R t.range.1
  have hv' := zero_lt_one.trans_le hv
  have hsR : w*(t.R/w^2) ≤ t.R := by
    rw [show w*(t.R/w^2)=t.R/w by field_simp]
    exact div_le_self ((mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le).trans t.range.1)
      (by linarith only [hw])
  have hvx := hvertex pos (pos t.z) t.W (mul_pos hw₀ hv') hsR hsmall
  have hW : ∀ x, (radial ∨ ∀ i, 0 ≤ basis.coord i (pos x-pos t.z)) → ‖pos x-pos t.z‖ ≤ t.R →
      t.W x ≤ t.R/w^2+C*‖pos x-pos t.z‖ := by
    intro x hx hy
    rw [← hdist] at hy ⊢
    exact t.modulus x hy (by simpa only [stepsFor,mem_setOf_eq,map_sub] using hx)
  obtain ⟨hshift,hnear⟩ := hvx hW
  exact m.make_witness pos hdist basis t hlist hq
    (fun i hi => Finset.mem_image_of_mem _ (hmem i hi)) hb hA' hB hcover
    (by simpa only [add_sub_cancel_right] using hc) hbc hδ hδ' hgap hH hw hw'
    hw₁ hw₂ hw₃ hslack (Nat.cast_nonneg N) hL hv hsize hscale hcut hlarge ha' _
    hshift hnear hstep (hfit t.R t.range.1) (hfit' t.R t.range.1) he hlo hpay

end
end FiniteRange.Games.TranslateModel
