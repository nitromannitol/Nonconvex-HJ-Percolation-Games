import FiniteRange.Games.Stationarity
import FiniteRange.Games.ContactStationary
import FiniteRange.Games.AlmostAdditive

/-! O1: a finite propagated continuation compares consecutive blocks
with their deterministic mean. The only random error is the maximal
centered continuation on the reachable Euclidean ball. -/

open MeasureTheory ProbabilityTheory

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [PseudoMetricSpace X]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem total_block_comparison (G : Game X I J) (rule : Rule) {D : ℝ}
    (hD : ∀ x i j, dist (G.next x i j) x≤D) (n m : ℕ) (x : X) (a C : ℝ)
    (h : ∀ y, dist y x≤D*n → |G.total rule m y-a|≤C) :
    |G.total rule (n+m) x-G.total rule n x-a|≤C := by
  have h₁ := G.iterate_local_le rule 1 1 zero_le_one hD
    (f := fun _ => a-C) (g := G.total rule m) n x (fun y hy => by linarith [(abs_le.mp (h y hy)).1])
  have h₂ := G.iterate_local_le rule 1 1 zero_le_one hD
    (f := G.total rule m) (g := fun _ => a+C) n x (fun y hy => by linarith [(abs_le.mp (h y hy)).2])
  have he : G.total rule (n+m) x=(G.bellman rule 1 1)^[n] (G.total rule m) x :=
    congrFun (G.evaluation_add rule 1 1 n m) x
  have he' : G.total rule n x=(G.bellman rule 1 1)^[n] (fun _ => 0) x :=
    congrFun (G.evaluation_iterate rule 1 1 n) x
  rw [← he] at h₁ h₂
  have h₁' := G.iterate_add_const rule 1 1 (fun _ => 0) (a-C) n x
  have h₂' := G.iterate_add_const rule 1 1 (fun _ => 0) (a+C) n x
  simp only [zero_add,one_pow,one_mul,← he'] at h₁' h₂'
  rw [h₁'] at h₁
  rw [h₂'] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Game

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d : ℕ} {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Ambient integer box cardinality, sufficient for polynomial unions of
all site evaluations within any reachable Euclidean ball. -/
theorem latticeBall_card_bound (x : Site d) (D : ℕ) (n : ℕ) :
    ((latticeBall_finite x (D*n)).toFinset).card≤(2*D*n+1)^d := by
  let S := (latticeBall_finite x (D*n)).toFinset
  let T : Finset (Site d) := Fintype.piFinset (fun i => Finset.Icc (x i-(D*n:ℕ)) (x i+(D*n:ℕ)))
  have hST : S⊆T := by
    intro y hy
    have hdist : dist (embed y) (embed x)≤D*n := (latticeBall_finite x (D*n)).mem_toFinset.mp hy
    change y∈Fintype.piFinset _
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hnorm : ‖embed y-embed x‖≤(D:ℝ)*n := by rwa [← dist_eq_norm]
    have hcoord := (PiLp.norm_apply_le (embed y-embed x) i).trans hnorm
    change |(y i:ℝ)-(x i:ℝ)|≤D*n at hcoord
    exact ⟨by exact_mod_cast (show (x i:ℝ)-D*n≤y i by linarith [(abs_le.mp hcoord).1]),
      by exact_mod_cast (show (y i:ℝ)≤x i+D*n by linarith [(abs_le.mp hcoord).2])⟩
  have hT : T.card=(2*D*n+1)^d := by
    unfold T
    rw [Fintype.card_piFinset]
    have hcard (i : Fin d) : (Finset.Icc (x i-(D*n:ℕ)) (x i+(D*n:ℕ))).card=2*D*n+1 := by
      rw [Int.card_Icc,show 2*D*n=2*(D*n) by ring]
      omega
    simp_rw [hcard]
    simp
  exact (Finset.card_le_card hST).trans hT.le

/-- Mean comparison reduces to the integral of the exact finite maximum
of centered continuation values, with no independence assumption. -/
theorem mean_block_comparison (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (hg : Measurable g) (hs : Stationary μ g) (p : Space d) (rule : Rule)
    (D : ℕ) (hD : ∀ i j, ‖embed (q i j)‖≤D)
    {M : ℝ} (hM : 0≤M) (hb : ∀ᵐ ω ∂μ, ∀ y i j, |g ω y i j-linearPotential p (q i j)|≤M)
    (n m : ℕ) :
    let a := fun n => ∫ ω, (sampleGame q g ω p).total rule n 0 ∂μ
    let S := (latticeBall_finite (0:Site d) (D*n)).toFinset
    letI : Nonempty ↥(insert 0 S) := ⟨⟨0,Finset.mem_insert_self _ _⟩⟩
    |a (n+m)-a n-a m|≤∫ ω,
      finiteMax (fun x : ↥(insert 0 S) => |(sampleGame q g ω p).total rule m x-a m|) ∂μ := by
  classical
  letI : MetricSpace (Site d) := euclideanMetric d
  letI : PseudoMetricSpace (Site d) := (euclideanMetric d).toPseudoMetricSpace
  letI : Dist (Site d) := (euclideanMetric d).toPseudoMetricSpace.toDist
  let a := fun n => ∫ ω, (sampleGame q g ω p).total rule n 0 ∂μ
  let S := (latticeBall_finite (0:Site d) (D*n)).toFinset
  let T := insert 0 S
  letI : Nonempty ↥T := ⟨⟨0,Finset.mem_insert_self _ _⟩⟩
  let B := fun ω => finiteMax (fun x : ↥T => |(sampleGame q g ω p).total rule m x-a m|)
  change |a (n+m)-a n-a m|≤∫ ω, B ω ∂μ
  have hm (k : ℕ) (x : Site d) : Measurable (fun ω => (sampleGame q g ω p).total rule k x) :=
    sample_evaluation_measurable q g hg p rule 1 1 k x
  have hbounded (k : ℕ) (x : Site d) : ∀ᵐ ω ∂μ, |(sampleGame q g ω p).total rule k x|≤M*k :=
    hb.mono fun ω h => (sampleGame q g ω p).total_bound rule h k x
  have hi (k : ℕ) : Integrable (fun ω => (sampleGame q g ω p).total rule k 0) μ :=
    Integrable.of_mem_Icc _ _ (hm k 0).aemeasurable ((hbounded k 0).mono fun ω h => abs_le.mp h)
  have hBa : |a m|≤M*m := by
    have ht := norm_integral_le_of_norm_le_const
      (μ := μ) (f := fun ω => (sampleGame q g ω p).total rule m 0)
      ((hbounded m 0).mono fun ω h => by simpa [Real.norm_eq_abs] using h)
    simpa [a,Real.norm_eq_abs] using ht
  have hBm : Measurable B := measurable_finiteMax fun x => continuous_abs.measurable.comp ((hm m x).sub_const (a m))
  have hBbound : ∀ᵐ ω ∂μ, B ω ∈ Set.Icc 0 (2*M*m) := by
    filter_upwards [hb] with ω hω
    refine ⟨(abs_nonneg _).trans (le_finiteMax (fun x : ↥T => |(sampleGame q g ω p).total rule m x-a m|)
      (Classical.choice inferInstance)), finiteMax_le _ _ ?_⟩
    intro y
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [(sampleGame q g ω p).total_bound rule hω m y,hBa])
  have hBi : Integrable B μ := Integrable.of_mem_Icc _ _ hBm.aemeasurable hBbound
  have hpoint (ω : Ω) : |(sampleGame q g ω p).total rule (n+m) 0-
      (sampleGame q g ω p).total rule n 0-a m|≤B ω := by
    apply (sampleGame q g ω p).total_block_comparison rule (D := D) (lattice_move_bound q hD) n m 0 (a m) (B ω)
    intro y hy
    have hy' : y∈S := (latticeBall_finite (0:Site d) (D*n)).mem_toFinset.mpr hy
    exact le_finiteMax (fun y : ↥T => |(sampleGame q g ω p).total rule m y-a m|)
      ⟨y,Finset.mem_insert_of_mem hy'⟩
  have hI := ((hi (n+m)).sub (hi n)).sub (integrable_const (a m))
  calc
    _ = |∫ ω, (sampleGame q g ω p).total rule (n+m) 0-
        (sampleGame q g ω p).total rule n 0-a m ∂μ| := by
      congr 1
      symm
      have he : (∫ ω, (sampleGame q g ω p).total rule (n+m) 0-
        (sampleGame q g ω p).total rule n 0-a m ∂μ) =
        (∫ ω, (sampleGame q g ω p).total rule (n+m) 0-(sampleGame q g ω p).total rule n 0 ∂μ)-
        ∫ _ : Ω, a m ∂μ := by
          exact integral_sub ((hi (n+m)).sub (hi n)) (integrable_const (a m))
      rw [he,integral_sub (hi (n+m)) (hi n)]
      simp [a]
    _ ≤ ∫ ω, |(sampleGame q g ω p).total rule (n+m) 0-
        (sampleGame q g ω p).total rule n 0-a m| ∂μ := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ)
        (fun ω => (sampleGame q g ω p).total rule (n+m) 0-(sampleGame q g ω p).total rule n 0-a m)
    _ ≤ _ := integral_mono_ae hI.abs hBi (Filter.Eventually.of_forall hpoint)

end
end FiniteRange.Games
