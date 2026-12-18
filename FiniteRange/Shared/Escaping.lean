import FiniteRange.Shared.Diagonal

/-! Disjointness and independence of cylinder events for the Games C5 tests. -/
open Filter MeasureTheory Set ProbabilityTheory
open scoped Function
namespace FiniteRange.Shared

variable {Z Ω I A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A] {f : Z → Ω → A}

theorem disjoint_subsequence (s : ℕ → Finset Z)
    (h : ∀ z, ∀ᶠ n in atTop, z ∉ s n) {P : ℕ → Prop} (hp : ∀ᶠ n in atTop, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, P (φ n)) ∧ Pairwise (Disjoint on (fun n => s (φ n))) := by
  classical
  have ht (i : ℕ) : ∃ j > i, P j ∧ ∀ k ≤ i, ∀ n ≥ j, Disjoint (s k) (s n) := by
    have ha : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (i+1), ∀ z ∈ s k, z ∉ s n :=
      (eventually_all_finset _).mpr fun k _ => (eventually_all_finset _).mpr fun z _ => h z
    obtain ⟨N,hN⟩ := eventually_atTop.mp ha
    obtain ⟨j,hj,hp',hj'⟩ := ((eventually_gt_atTop i).and (hp.and
      (eventually_ge_atTop N))).exists
    exact ⟨j,hj,hp',fun k hk n hn => Finset.disjoint_left.mpr fun z hz =>
      hN n (hj'.trans hn) k (Finset.mem_range.mpr (by omega)) z hz⟩
  choose g hg hg' hg'' using ht
  let φ : ℕ → ℕ := Nat.rec (g 0) (fun _ j => g j)
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun i => hg (φ i)
  have hd (i j : ℕ) (hij : i < j) : Disjoint (s (φ i)) (s (φ j)) :=
    hg'' (φ i) _ le_rfl _ (hφ.monotone (Nat.succ_le_of_lt hij))
  refine ⟨φ,hφ,?_,?_⟩
  · rintro (_|i)
    · exact hg' 0
    exact hg' (φ i)
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim (hd i j) (fun h' => (hd j i h').symm)

def Depends (f : Z → Ω → A) (s : Finset Z) (E : Set Ω) :=
  ∀ ω ω', (∀ z ∈ s, f z ω = f z ω') → ω ∈ E → ω' ∈ E

variable {s t : Finset Z} {E F : Set Ω}

omit [MeasurableSpace Ω] in
theorem Depends.cylinder (h : Depends f s E) :
    MeasurableSet[MeasurableSpace.comap (fun ω (z : s) => f z ω) inferInstance] E := by
  let g := fun ω (z : s) => f z ω
  refine ⟨g '' E,(g '' E).toFinite.measurableSet,?_⟩
  ext ω
  exact ⟨fun ⟨ω',hω',he⟩ => h ω' ω (fun z hz => congrFun he ⟨z,hz⟩) hω',
    fun hω => ⟨ω,hω,rfl⟩⟩

theorem Depends.measurable (h : Depends f s E) (hm : ∀ z, Measurable (f z)) :
    MeasurableSet E :=
  (measurable_iff_comap_le.mp
    (measurable_pi_lambda _ (fun z : s => hm z))) _ h.cylinder

omit [IsProbabilityMeasure μ] in
theorem Depends.independent (h : Depends f s E) (h' : Depends f t F) (hd : Disjoint s t)
    (hi : iIndepFun f μ) (hm : ∀ z, Measurable (f z)) : IndepSet E F μ :=
  (indep_iff_forall_indepSet μ).mp
    ((IndepFun_iff_Indep _ _ _).mp (hi.indepFun_finset s t hd hm)) _ _ h.cylinder h'.cylinder

open scoped Function in
theorem independent_cylinders (hi : iIndepFun f μ) (hm : ∀ z, Measurable (f z))
    (s : I → Finset Z) (E : I → Set Ω) (he : ∀ i, Depends f (s i) (E i))
    (hd : Pairwise (Disjoint on s)) : iIndepSet E μ := by
  classical
  apply (iIndepSet_iff_meas_biInter (fun i => (he i).measurable hm)).mpr
  intro u
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hu ih =>
    have hsub : Depends f (u.biUnion s) (⋂ j ∈ u, E j) := by
      intro ω ω' hh hω
      simp only [mem_iInter] at hω ⊢
      exact fun j hj => he j ω ω' (fun z hz => hh z (Finset.mem_biUnion.mpr ⟨j,hj,hz⟩)) (hω j hj)
    have hdis : Disjoint (s i) (u.biUnion s) := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨j,hj,hzj⟩ := Finset.mem_biUnion.mp hz'
      exact Finset.disjoint_left.mp (hd (show i ≠ j from fun e => hu (e ▸ hj))) hz hzj
    rw [Finset.set_biInter_insert,Finset.prod_insert hu,
      ((he i).independent hsub hdis hi hm).measure_inter_eq_mul,ih]

open Topology
open scoped ENNReal in
theorem endpoint_of_escaping (hi : iIndepFun f μ) (hm : ∀ z, Measurable (f z))
    {X : Ω → ℕ → I → ℝ} {a : ℝ} (size : I → ℕ)
    {error : ℕ → ℝ} (he : Tendsto error atTop (𝓝 0))
    (s : ℕ → ℕ → Finset Z) (E : ℕ → ℕ → Set Ω)
    (hs : ∀ k z, ∀ᶠ n in atTop, z ∉ s k n)
    (h : ∀ k, ∃ p : ℝ≥0∞, p ≠ 0 ∧ ∀ᶠ n in atTop,
      Depends f (s k n) (E k n) ∧ p ≤ μ (E k n) ∧
      ∀ ω ∈ E k n, ∀ i, size i ≤ k → |X ω n i - a| ≤ error k) :
    ∀ᵐ ω ∂μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i, Tendsto (fun k => X ω (φ k) i) atTop (𝓝 a) := by
  choose p hp h' using h
  choose φ hφ ht hd using fun k => disjoint_subsequence (s k) (hs k) (h' k)
  exact simultaneous_endpoint size he (fun k j => E k (φ k j)) φ
    (fun k => (hφ k).tendsto_atTop)
    (fun k j => (ht k j).1.measurable hm)
    (fun k => independent_cylinders hi hm _ _ (fun j => (ht k j).1) (hd k))
    (fun k => ⟨p k,hp k,fun j => (ht k j).2.1⟩)
    (fun k j => (ht k j).2.2)

end FiniteRange.Shared
