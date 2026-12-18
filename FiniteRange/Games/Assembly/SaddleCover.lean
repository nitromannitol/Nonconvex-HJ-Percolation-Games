import FiniteRange.Games.Assembly.SaddleControl
import FiniteRange.Games.GeneralCone

/-! S5. On the move span, strictly worse unilateral deviations at
every unit symbol zero give a uniform margin at large bounded-symbol tilts. -/
open scoped RealInnerProductSpace
namespace FiniteRange.Games
noncomputable section
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}

def StrictSaddles (q : I → J → Site d) (rule : Rule) : Prop :=
  ∀ p ∈ moveSpan q, ‖p‖=1 → symbol q rule p=0 →
    ∃ i j, q i j ≠ 0 ∧
      (∀ k, k ≠ i → -linearPotential p (q k j) < -linearPotential p (q i j)) ∧
      (∀ l, l ≠ j → -linearPotential p (q i j) < -linearPotential p (q i l))

theorem strict_saddle_cover (q : I → J → Site d) (rule : Rule)
    (hs : StrictSaddles q rule) (A L : ℝ) (hL : 0 < L) :
    ∃ R : ℝ, 0<R ∧ ∀ p ∈ moveSpan q, R≤‖p‖ → |symbol q rule p|≤A →
      ∃ i j, q i j ≠ 0 ∧ SaddleMargin q i j p L := by
  classical
  let E := ↥(moveSpan q)
  let σ : E → ℝ := fun p => symbol q rule p
  let gap : I × J → I ⊕ J → Space d → ℝ := fun a r p =>
    if q a.1 a.2=0 then 0 else match r with
    | .inl k => if k=a.1 then ‖p‖ else
        linearPotential p (q k a.2)-linearPotential p (q a.1 a.2)
    | .inr l => if l=a.2 then ‖p‖ else
        linearPotential p (q a.1 a.2)-linearPotential p (q a.1 l)
  let loss : I × J → E → ℝ := fun a p => finiteMin fun r => gap a r p
  have hc (a : I × J) (r : I ⊕ J) : Continuous (gap a r) := by
    by_cases hn : q a.1 a.2=0
    · simp [gap,hn,continuous_const]
    cases r with
    | inl k =>
      by_cases hk : k=a.1
      · simpa [gap,hk,hn] using (continuous_norm (E:=Space d))
      · simp [gap,hk,hn]; exact (linearPotential_continuous_slope (q k a.2)).sub
          (linearPotential_continuous_slope (q a.1 a.2))
    | inr l =>
      by_cases hl : l=a.2
      · simpa [gap,hl,hn] using (continuous_norm (E:=Space d))
      · simp [gap,hl,hn]; exact (linearPotential_continuous_slope (q a.1 a.2)).sub
          (linearPotential_continuous_slope (q a.1 l))
  have hl (a : I × J) : Continuous (loss a) :=
    (continuous_finiteMin_functions (gap a) (hc a)).comp continuous_subtype_val
  have hh (a : I × J) (p : E) (t : ℝ) (ht : 0≤t) : loss a (t • p)=t*loss a p := by
    have he (x : Site d) : linearPotential (t • (p:Space d)) x=t*linearPotential (p:Space d) x := by
      change ⟪t • (p:Space d),embed x⟫=t*⟪(p:Space d),embed x⟫
      exact real_inner_smul_left _ _ _
    have hg (r : I ⊕ J) : gap a r (t • (p:Space d))=t*gap a r p := by
      cases r <;> simp [gap,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,mul_ite,mul_sub]
    change finiteMin (fun r => gap a r (t • (p:Space d)))=t*finiteMin (fun r => gap a r p)
    simp_rw [hg]
    simpa only [add_zero] using finiteMin_affine t 0 ht (fun r => gap a r p)
  have hz (p : E) (hp : ‖p‖=1) (hσ : σ p=0) : ∃ a, 0<loss a p := by
    obtain ⟨i,j,hij,hi,hj⟩ := hs p p.property hp hσ
    have hg (r : I ⊕ J) : 0<gap (i,j) r p := by
      have hn : ‖(p:Space d)‖=1 := hp
      cases r with
      | inl k =>
        by_cases hk : k=i
        · simp [gap,hij,hk,hn]
        · simpa [gap,hij,hk] using sub_pos.mpr (neg_lt_neg_iff.mp (hi k hk))
      | inr l =>
        by_cases hl' : l=j
        · simp [gap,hij,hl',hn]
        · simpa [gap,hij,hl'] using sub_pos.mpr (neg_lt_neg_iff.mp (hj l hl'))
    exact ⟨(i,j),hg (argmin fun r => gap (i,j) r p)⟩
  obtain ⟨R,hR,hcover⟩ := compact_escape_cover σ loss
    ((symbol_continuous q rule).comp continuous_subtype_val) hl
    (fun p _ ht => symbol_homogeneous q rule p ht) hh hz A L
  refine ⟨R,hR,?_⟩
  intro p hp hn hσ
  obtain ⟨⟨i,j⟩,hm⟩ := hcover ⟨p,hp⟩ hn hσ
  have hg (r : I ⊕ J) : L≤gap (i,j) r p := hm.trans (finiteMin_le _ r)
  have hij : q i j ≠ 0 := by
    intro he
    exact hL.not_ge (by simpa [gap,he] using hg (.inl i))
  exact ⟨i,j,hij,fun k hk => by simpa [gap,hij,hk] using hg (.inl k),
    fun l hl' => by simpa [gap,hij,hl'] using hg (.inr l)⟩

end
end FiniteRange.Games
