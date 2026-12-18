import FiniteRange.Games.RetainedUpperTail
import FiniteRange.Games.TreeDuality
import FiniteRange.Games.EscapingTree

/-! O4. Every escaping bounded-symbol sequence has a subsequence on
which the true finite-horizon value concentrates, at each fixed
tolerance, around the limit of a single retained tree at its bounded
residual slope. In particular the upper and lower levels of every
permitted deviation class have vanishing gap. -/

open MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace
namespace FiniteRange.Games
noncomputable section

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype A] [Nonempty A] {d : ℕ}

theorem linearPotential_neg_slope (p : Space d) (x : Site d) :
    linearPotential (-p) x= -linearPotential p x := by
  change ⟪-p,embed x⟫= -⟪p,embed x⟫
  exact inner_neg_left _ _

theorem TurnTree.dual_tiltedTotal (T : TurnTree A) (q : A→Site d) (g : Ω→PayoffField (Site d) A Unit)
    (ω : Ω) (p : Space d) (n : ℕ) (x : Site d) :
    T.dual.tiltedTotal q p (negPayoffField g ω) n x= -T.tiltedTotal q (-p) (g ω) n x := by
  unfold TurnTree.tiltedTotal
  have he : (fun y l => negPayoffField g ω y l ()-linearPotential p (q l))=
      (fun y l => -(g ω y l ()-linearPotential (-p) (q l))) := by
    funext y l
    rw [linearPotential_neg_slope]
    dsimp [negPayoffField]
    ring
  rw [he,T.dual_total_neg]

theorem escaping_tied_tree_tail (tree : TurnTree A) (q : A→Site d)
    (g : Ω→PayoffField (Site d) A Unit) {M : ℝ} (hs : StandingHypotheses μ g M)
    (E : Submodule ℝ (Space d)) (hq : ∀ a, embed (q a)∈E)
    (hprogress : ∀ e : Space d, e∈E → ‖e‖=1 → tree.value (fun l=> -linearPotential e (q l))=0 →
      ∃ u : Space d, ∃ a>0, ∀ p : TurnTree.MaxTurnPlan (tree.orderedRetained (fun l=> -linearPotential e (q l))),
        ∀ r : TurnTree.MinTurnPlan (tree.orderedRetained (fun l=> -linearPotential e (q l))),
        a≤(tree.orderedRetained (fun l=> -linearPotential e (q l))).planValue (fun l=>linearPotential u (q l)) p r)
    (p : ℕ→Space d) (hpE : ∀ n, p n∈E) (hp : Tendsto (fun n=>‖p n‖) atTop atTop)
    {C : ℝ} (hσ : ∀ᶠ n in atTop, |tree.value (fun l=> -linearPotential (p n) (q l))|≤C) :
    ∃ φ : ℕ→ℕ, StrictMono φ ∧ ∃ h : ℕ→ℝ,
      ∀ ε>0, ∀ᶠ j in atTop, ∃ c>0, ∀ᶠ n : ℕ in atTop, ∀ x : Site d,
        μ.real {ω | ε< |tree.tiltedTotal q (p (φ j)) (g ω) n x/n-h j|}≤4*Real.exp (-c*n) := by
  let Q : A→E := fun l => ⟨-embed (q l),E.neg_mem (hq l)⟩
  let p' : ℕ→E := fun n => ⟨p n,hpE n⟩
  have hQ (p : E) : (fun l=>⟪p,Q l⟫)=(fun l=> -linearPotential (p:Space d) (q l)) := by
    funext l
    change ⟪(p:Space d),-embed (q l)⟫=_
    exact inner_neg_right _ _
  obtain ⟨φ,hφ,r',R,e',he,hσe,hr,hesc,hret,hgap⟩ := escaping_tree_selection tree Q p' hp (by simpa only [hQ] using hσ)
  let r : ℕ→Space d := fun j => r' j
  let e : Space d := e'
  simp only [hQ] at hσe hret hgap
  obtain ⟨u,a,ha,hgain⟩ := hprogress e e'.property he hσe
  let T := tree.orderedRetained (fun l=> -linearPotential e (q l))
  have hR : 0≤R := by obtain ⟨j,hj⟩ := hr.exists; exact (norm_nonneg _).trans hj
  obtain ⟨D,hD⟩ := exists_nat_gt (∑ l : A, ‖embed (q l)‖)
  have hm (l : A) : ‖embed (q l)‖≤D :=
    (Finset.single_le_sum (fun l _=>norm_nonneg (embed (q l))) (Finset.mem_univ l)).trans hD.le
  obtain ⟨v,hv,htail⟩ := observed_tree_limit_function T q u ha hgain g hs hm (Nat.cast_nonneg D)
  let v' := fun p : Space d=> -v (-p)
  have hv' (s t : Space d) : |v' s-v' t|≤(D:ℝ)*dist s t := by
    dsimp [v']
    rw [neg_sub_neg,abs_sub_comm]
    simpa only [dist_neg_neg] using hv (-s) (-t)
  have htail' : ∀ s ε, 0<ε → ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Site d,
      μ.real {ω | ε< |T.dual.tiltedTotal q s (negPayoffField g ω) n x/n-v' s|}≤2*Real.exp (-c*n) := by
    intro s ε hε
    obtain ⟨c,hc,h⟩ := htail (-s) ε hε
    refine ⟨c,hc,?_⟩
    filter_upwards [h] with n hn x
    have hh (ω : Ω) : |T.dual.tiltedTotal q s (negPayoffField g ω) n x/n-v' s|=
        |T.tiltedTotal q (-s) (g ω) n x/n-v (-s)| := by
      rw [T.dual_tiltedTotal,neg_div]
      dsimp [v']
      rw [neg_sub_neg,abs_sub_comm]
    simpa only [hh] using hn x
  refine ⟨φ,hφ,fun j=>v (r j),fun ε hε=>?_⟩
  obtain ⟨κ,hκ,hup⟩ := retained_upper_tail tree T q u ha hgain g hs D hm R hR v hv htail hε
  obtain ⟨κ',hκ',hlo⟩ := retained_upper_tail tree.dual T.dual q u ha (T.dual_gain _ a hgain)
    (negPayoffField g) (negPayoffField_standing g hs) D hm R hR v' hv' htail' hε
  filter_upwards [hr,hret,hgap κ,hgap κ'] with j hj hretj hgapj hgapj'
  let f := fun l=> -linearPotential (p (φ j)-r j) (q l)
  have hf : tree.value f=0 := hretj.1
  have hT : tree.orderedRetained f=T := hretj.2
  obtain ⟨c₀,hc₀,h₀⟩ := hup f hf hT hgapj (r j) hj
  obtain ⟨c₁,hc₁,h₁⟩ := hlo (fun l=> -f l) (by rw [tree.dual_value_neg,hf,neg_zero])
    (by rw [tree.dual_orderedRetained_neg,hT]) (tree.dual_separatedGaps_neg f κ' hgapj') (-r j) (by simpa using hj)
  let c := min c₀ c₁
  refine ⟨c,lt_min hc₀ hc₁,?_⟩
  filter_upwards [h₀,h₁] with n hn₀ hn₁ x
  have hsplit (ω : Ω) : (fun y l => g ω y l ()-linearPotential (r j) (q l)+f l)=
      (fun y l=>g ω y l ()-linearPotential (p (φ j)) (q l)) := by
    funext y l
    dsimp [f]
    rw [← linearPotential_sub]
    ring
  have hneg (ω : Ω) : (fun y l => negPayoffField g ω y l ()-linearPotential (-r j) (q l)+ -f l)=
      (fun y l=> -(g ω y l ()-linearPotential (p (φ j)) (q l))) := by
    funext y l
    rw [linearPotential_neg_slope]
    have hh := congrFun (congrFun (hsplit ω) y) l
    dsimp [negPayoffField]
    linarith only [hh]
  let A₀ := {ω | v (r j)+ε<tree.tiltedTotal q (p (φ j)) (g ω) n x/n}
  let A₁ := {ω | tree.tiltedTotal q (p (φ j)) (g ω) n x/n<v (r j)-ε}
  have hu : μ.real A₀≤2*Real.exp (-c₀*n) := by
    dsimp [A₀,TurnTree.tiltedTotal]
    simpa only [hsplit] using hn₀ x
  have hl : μ.real A₁≤2*Real.exp (-c₁*n) := by
    have hh := hn₁ x
    simp only [hneg,tree.dual_total_neg,neg_div,v',neg_neg] at hh
    apply (measureReal_mono (s₂ := {ω | -v (r j)+ε<
      -(tree.total q (fun y l => g ω y l ()-linearPotential (p (φ j)) (q l)) n x/n)}) ?_ (measure_ne_top μ _)).trans hh
    intro ω hω
    dsimp [A₁,TurnTree.tiltedTotal] at hω
    change -v (r j)+ε< -(tree.total q (fun y l => g ω y l ()-linearPotential (p (φ j)) (q l)) n x/n)
    linarith only [hω]
  have hsub : {ω | ε< |tree.tiltedTotal q (p (φ j)) (g ω) n x/n-v (r j)|}⊆A₀∪A₁ := by
    intro ω hω
    change ε< |tree.tiltedTotal q (p (φ j)) (g ω) n x/n-v (r j)| at hω
    rcases lt_abs.mp hω with h|h
    · left; exact by dsimp [A₀]; linarith only [h]
    · right; exact by dsimp [A₁]; linarith only [h]
  refine (measureReal_mono hsub (measure_ne_top μ _)).trans ((measureReal_union_le _ _).trans ?_)
  have h₀' := Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right (min_le_left c₀ c₁) (Nat.cast_nonneg (α:=ℝ) n)] : -c₀*n≤ -c*n)
  have h₁' := Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right (min_le_right c₀ c₁) (Nat.cast_nonneg (α:=ℝ) n)] : -c₁*n≤ -c*n)
  linarith only [hu,hl,h₀',h₁']

end
end FiniteRange.Games
