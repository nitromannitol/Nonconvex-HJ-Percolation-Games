import FiniteRange.Games.ScaleTests
import FiniteRange.Games.EndpointBounds

/-! C7: each test may be translated to any starting site. Tests in
transversely separated strips are independent, also when placed along
any lattice direction with a nonzero transverse component. -/

open Filter Topology MeasureTheory ProbabilityTheory

namespace FiniteRange.Games.Counterexample

noncomputable section

def shiftedSupport (z : PlaneSite) (S : Finset (PlaneSite×Bool)) : Finset (PlaneSite×Bool) :=
  S.image (fun a => (a.1+z,a.2))

theorem shiftedTest_readsOnly (z : PlaneSite) (S : Finset (PlaneSite×Bool))
    {E : Set (BondField PlaneSite)} (h : ReadsOnly E S) :
    ReadsOnly (shiftBond z ⁻¹' E) (shiftedSupport z S) := by
  intro ω ω' hagree
  apply h
  intro a ha
  exact hagree (a.1+z,a.2) (Finset.mem_image.mpr ⟨a,ha,rfl⟩)

theorem shiftedTest_probability (p : unitInterval) (z : PlaneSite)
    {E : Set (BondField PlaneSite)} (hE : MeasurableSet E) :
    (bondLaw PlaneSite p).real (shiftBond z ⁻¹' E) = (bondLaw PlaneSite p).real E := by
  rw [measureReal_def,measureReal_def,← Measure.map_apply (shiftBond_measurable z) hE,shiftBond_law]

theorem longSupport_transverse {a W m L : ℤ} (ha : 0 ≤ a) (_hW : 0 ≤ W)
    {b : PlaneSite×Bool} (hb : b ∈ longSupport a W m L) :
    |transverse b.1| ≤ a+W := by
  simp only [longSupport,Finset.mem_union] at hb
  rcases hb with (hb|hb)|hb
  all_goals have h := rectangleSupport_constraints hb; exact abs_le.mpr ⟨by omega,by omega⟩

theorem shortSupport_transverse {a W m L : ℤ} (ha : 0 ≤ a) (_hW : 0 ≤ W)
    {b : PlaneSite×Bool} (hb : b ∈ shortSupport a W m L) :
    |transverse b.1| ≤ a+W := by
  simp only [shortSupport,Finset.mem_union] at hb
  rcases hb with (hb|hb)|hb
  all_goals have h := rectangleSupport_constraints hb; exact abs_le.mpr ⟨by omega,by omega⟩

theorem shiftedSupport_disjoint {S T : Finset (PlaneSite×Bool)} {radius : ℤ}
    (hS : ∀ b ∈ S, |transverse b.1| ≤ radius)
    (hT : ∀ b ∈ T, |transverse b.1| ≤ radius)
    (x y : PlaneSite) (hsep : 2*radius < |transverse x-transverse y|) :
    Disjoint (shiftedSupport x S) (shiftedSupport y T) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨b,hb',he⟩ := Finset.mem_image.mp ha
  obtain ⟨c,hc',he'⟩ := Finset.mem_image.mp hb
  have hz : b.1+x = c.1+y := congrArg Prod.fst (he.trans he'.symm)
  have htrans := congrArg transverse hz
  rw [transverse_add,transverse_add] at htrans
  have hb₁ := abs_le.mp (hS b hb')
  have hc₁ := abs_le.mp (hT c hc')
  have hbound : |transverse x-transverse y| ≤ 2*radius := abs_le.mpr ⟨by omega,by omega⟩
  omega

section Independence

variable {X : Type*}

def bondCoordinates (S : Finset (X×Bool)) (ω : BondField X) : S → Bool :=
  fun a => ω a.1.1 a.1.2

theorem ReadsOnly.cylinder {E : Set (BondField X)} {S : Finset (X×Bool)}
    (h : ReadsOnly E S) :
    MeasurableSet[MeasurableSpace.comap (bondCoordinates S) inferInstance] E := by
  refine ⟨bondCoordinates S '' E,(Set.toFinite _).measurableSet,?_⟩
  ext ω
  exact ⟨fun ⟨ω',hω',he⟩ => (h ω' ω (fun a ha => congrFun he ⟨a,ha⟩)).mp hω',
    fun hω => ⟨ω,hω,rfl⟩⟩

theorem ReadsOnly.independent (p : unitInterval) {S T : Finset (X×Bool)}
    {E F : Set (BondField X)} (hE : ReadsOnly E S) (hF : ReadsOnly F T)
    (hd : Disjoint S T) : IndepSet E F (bondLaw X p) :=
  (indep_iff_forall_indepSet _).mp
    ((IndepFun_iff_Indep _ _ _).mp ((individualBond_independent X p).indepFun_finset S T hd
      (fun a => (measurable_pi_apply a.2).comp (measurable_pi_apply a.1)))) _ _
      hE.cylinder hF.cylinder

/-- Arbitrarily many tests on disjoint finite bond supports are jointly
independent, not merely pairwise independent. -/
theorem independent_disjoint_tests (p : unitInterval) {A : Type*}
    (S : A → Finset (X×Bool)) (E : A → Set (BondField X))
    (hE : ∀ i, ReadsOnly (E i) (S i))
    (hd : Pairwise fun i j => Disjoint (S i) (S j)) :
    iIndepSet E (bondLaw X p) := by
  classical
  apply (iIndepSet_iff_meas_biInter (fun i => finiteSupport_measurable _ (hE i))).mpr
  intro u
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hu ih =>
    have hsub : ReadsOnly (⋂ j ∈ u, E j) (u.biUnion S) := by
      intro ω ω' hh
      simp only [Set.mem_iInter]
      exact ⟨fun h j hj => (hE j ω ω' (fun a ha =>
        hh a (Finset.mem_biUnion.mpr ⟨j,hj,ha⟩))).mp (h j hj),
        fun h j hj => (hE j ω ω' (fun a ha =>
        hh a (Finset.mem_biUnion.mpr ⟨j,hj,ha⟩))).mpr (h j hj)⟩
    have hdis : Disjoint (S i) (u.biUnion S) := by
      apply Finset.disjoint_left.mpr
      intro b hb hb'
      obtain ⟨j,hj,hbj⟩ := Finset.mem_biUnion.mp hb'
      exact Finset.disjoint_left.mp (hd (show i ≠ j from fun e => hu (e ▸ hj))) hb hbj
    rw [Finset.set_biInter_insert, Finset.prod_insert hu,
      ReadsOnly.independent p (hE i) hsub hdis |>.measure_inter_eq_mul, ih]

end Independence

theorem game_shift_evaluation (ω : BondField PlaneSite) (z : PlaneSite)
    (rule : Rule) (a b : ℝ) (n : ℕ) (x : PlaneSite) :
    (game upward (shiftBond z ω)).evaluation rule a b n x =
      (game upward ω).evaluation rule a b n (x+z) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Game.evaluation_succ,Game.evaluation_succ,Game.bellman,Game.bellman]
    congr 1
    funext i j
    have hr : (game upward (shiftBond z ω)).reward x i j =
        (game upward ω).reward (x+z) i j := by cases i <;> rfl
    rw [hr,ih]
    have hstep : (game upward (shiftBond z ω)).next x i j+z =
        (game upward ω).next (x+z) i j := by
      change x+displacement upward i j+z = x+z+displacement upward i j
      abel
    rw [hstep]

theorem game_shift_discount (ω : BondField PlaneSite) (z : PlaneSite)
    (rule : Rule) {rate : ℝ} (hr : 0 < rate) (hr' : rate ≤ 1) (x : PlaneSite) :
    (game upward (shiftBond z ω)).discountValue rule rate x =
      (game upward ω).discountValue rule rate (x+z) := by
  apply tendsto_nhds_unique
    ((game upward (shiftBond z ω)).discount_tendsto rule hr hr' zero_le_one
      (reward_abs_le_one upward (shiftBond z ω)) x)
  have h := (game upward ω).discount_tendsto rule hr hr' zero_le_one (reward_abs_le_one upward ω) (x+z)
  simpa only [Game.discountTrunc, ← game_shift_evaluation ω z] using h

theorem longTest_at_center (ω : BondField PlaneSite) (z : PlaneSite)
    {a W m : ℤ} (ha : 1 < a) (hm : 0 < m)
    (h : LongTest (shiftBond z ω) a W m 12) (rule : Rule) :
    (5:ℝ)/6 ≤ (game upward ω).average rule (12*m).toNat z := by
  have hn : 0 < (12*m).toNat := by omega
  have hval := longTest_values (shiftBond z ω) (H := 0) (L := 12)
    (by omega) (by omega) hm (by norm_num) (by omega) h rule (0:PlaneSite)
    (by norm_num [transverse]) (by norm_num [height]) hn (by omega) (by omega)
    (rate := 1) zero_lt_one le_rfl
  have hmreal : 0 < (m:ℝ) := by exact_mod_cast hm
  have he : (1:ℝ) - ((2*m+0).toNat:ℝ)/((12*m).toNat:ℝ) = 5/6 := by
    have hnum : ((2*m+0).toNat:ℝ) = ((2*m+0:ℤ):ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ 2*m+0))
    have hden : ((12*m).toNat:ℝ) = ((12*m:ℤ):ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ 12*m))
    rw [hnum,hden]
    push_cast
    field_simp
    ring
  rw [he] at hval
  simpa only [Game.average,Game.total,game_shift_evaluation,zero_add] using hval.1

theorem shortTest_at_center (ω : BondField PlaneSite) (z : PlaneSite)
    {a W m : ℤ} (ha : 1 < a) (hW : 0 ≤ W) (hm : 0 < m)
    (h : ShortTest (shiftBond z ω) a W m 12) (rule : Rule) :
    (game upward ω).average rule (12*m).toNat z ≤ (7:ℝ)/12 := by
  have hn : 0 < (12*m).toNat := by omega
  have hval := shortTest_values (shiftBond z ω) (H := 0) (L := 12)
    (by omega) (by omega) hW hm (by norm_num) (by omega) h rule (0:PlaneSite)
    (by norm_num [transverse]) (by norm_num [height]) hn (by omega)
    (rate := 1) zero_lt_one le_rfl
  have hmreal : 0 < (m:ℝ) := by exact_mod_cast hm
  have he : (1:ℝ)/2 + ((2*m+0).toNat:ℝ)/(2*((12*m).toNat:ℝ)) = 7/12 := by
    have hnum : ((2*m+0).toNat:ℝ) = ((2*m+0:ℤ):ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ 2*m+0))
    have hden : ((12*m).toNat:ℝ) = ((12*m:ℤ):ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ 12*m))
    rw [hnum,hden]
    push_cast
    field_simp
    ring
  rw [he] at hval
  simpa only [Game.average,Game.total,game_shift_evaluation,zero_add] using hval.1

/-- C7: two separated tests give a value gap of at least one quarter for
every order at horizon 12m, and both tests have product probability. -/
theorem two_start_gap (p : unitInterval) {a W m : ℤ} (ha : 1 < a) (hW : 0 ≤ W)
    (hm : 0 < m) (x y : PlaneSite) (hsep : 2*(a+W) < |transverse x-transverse y|) :
    (bondLaw PlaneSite p).real {ω | ∀ rule,
      1/4 ≤ (game upward ω).average rule (12*m).toNat x -
        (game upward ω).average rule (12*m).toNat y} ≥
      (bondLaw PlaneSite p).real {ω | LongTest ω a W m 12} *
      (bondLaw PlaneSite p).real {ω | ShortTest ω a W m 12} := by
  let E := shiftBond x ⁻¹' {ω | LongTest ω a W m 12}
  let F := shiftBond y ⁻¹' {ω | ShortTest ω a W m 12}
  have hE := shiftedTest_readsOnly x _ (LongTest_readsOnly a W m 12)
  have hF := shiftedTest_readsOnly y _ (ShortTest_readsOnly a W m 12)
  have hd := shiftedSupport_disjoint (S := longSupport a W m 12) (T := shortSupport a W m 12)
    (fun b hb => longSupport_transverse (by omega : 0 ≤ a) hW hb)
    (fun b hb => shortSupport_transverse (by omega : 0 ≤ a) hW hb) x y hsep
  have hi := (ReadsOnly.independent p hE hF hd).measure_inter_eq_mul
  have heq : (bondLaw PlaneSite p).real (E∩F) =
      (bondLaw PlaneSite p).real E * (bondLaw PlaneSite p).real F := by
    simp only [E,F,measureReal_def,hi,ENNReal.toReal_mul]
  rw [← shiftedTest_probability p x (LongTest_measurable a W m 12),
    ← shiftedTest_probability p y (ShortTest_measurable a W m 12), ← heq]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω rule
  have h₁ := longTest_at_center ω x ha hm (show LongTest (shiftBond x ω) a W m 12 from hω.1) rule
  have h₂ := shortTest_at_center ω y ha hW hm (show ShortTest (shiftBond y ω) a W m 12 from hω.2) rule
  linarith

end
end FiniteRange.Games.Counterexample
