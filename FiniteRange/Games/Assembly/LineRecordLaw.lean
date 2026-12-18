import FiniteRange.Games.Assembly.LineIndependent
import FiniteRange.Games.Assembly.LineRecordAbs
import FiniteRange.Games.ContactStationary

/-! L8. Shift the witness at the record site to zero, then count
the possible sites on the generator line. -/
open Set MeasureTheory Filter
namespace FiniteRange.Games
noncomputable section
variable {I J Ω : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem lineContact_shift_bound (q : I→J→ℤ) (g : Ω → PayoffField ℤ I J)
    (hg : Measurable g) (hs : Stationary μ g) (rule : Rule)
    {D : ℝ} (hmove : ∀ i j, |(q i j:ℝ)|≤D) (c : ℝ) {C : ℝ} (hC : 0≤C)
    (k : ℤ) (both : Prop) {R : ℝ} (hR : 0≤R) (y : ℤ) [IsFiniteMeasure μ] :
    μ.real (lineContact q g rule D c C k both R y) ≤
      μ.real (lineContact q g rule D c C k both R 0) := by
  let E := lineContact q (id : PayoffField ℤ I J → _) rule D c C k both R 0
  have hm : MeasurableSet E := (restrictionSigma_le_ambient id measurable_id _) _
    (lineContact_local q id rule hmove c hC k both hR)
  have hsub : lineContact q g rule D c C k both R y ⊆ (fun ω x => g ω (x+y)) ⁻¹' E := by
    rintro ω ⟨W,hW⟩
    refine ⟨fun x => W (x+y),by simpa using hW.1,fun _ => hW.2.1 _,?_,?_⟩
    · intro x z hx hz hord
      have h1 := hW.2.2.1 (x+y) (z+y) (by simpa using hx) (by simpa using hz)
        (by simpa only [add_sub_add_right_eq_sub] using hord)
      simpa only [add_sub_add_right_eq_sub] using h1
    · intro x hx hw
      have he := S_iterate_translate q (g ω) rule y W 1 x
      rw [Function.iterate_one,Function.iterate_one] at he
      exact he.trans_le (hW.2.2.2 (x+y) (by simpa using hx) hw)
  have hg' : Measurable (fun ω x => g ω (x+y)) :=
    measurable_pi_iff.mpr (fun x => (measurable_pi_apply (x+y)).comp hg)
  apply (measureReal_mono hsub).trans_eq
  rw [measureReal_def,← Measure.map_apply hg' hm,hs y,Measure.map_apply hg hm]
  rfl

def LineOrderBound (q : I→J→ℤ) (g : PayoffField ℤ I J) (rule : Rule)
    (C : ℝ) (k : ℤ) (both : Prop) : Prop :=
  ∀ n : ℕ, 0<n → ∀ x z : ℤ, k≤z-x ∨ (both ∧ k≤x-z) →
    (latticeGame q g).total rule n x-(latticeGame q g).total rule n z≤C*|((z-x:ℤ):ℝ)|

theorem line_record_probability (q : I→J→ℤ) (g : Ω → PayoffField ℤ I J)
    (hg : Measurable g) (hs : Stationary μ g) (rule : Rule)
    {D : ℕ} (hD : 1≤D) (hmove : ∀ i j, |(q i j:ℝ)|≤D) {k : ℤ} (hk : 1≤k)
    (both : Prop) {C M c η R : ℝ} (hC : 0≤C) (hM : 0≤M)
    (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    (horder : ∀ᵐ ω ∂μ, LineOrderBound q (g ω) rule C k both)
    {n : ℕ} (hn : 0<n) (hR : 0≤R) (hsize : R+(M+|c|)≤η*n) :
    μ.real {ω | c+η < (latticeGame q (g ω)).average rule n 0} ≤
      (2*(D:ℝ)*n+1) * μ.real (lineContact q g rule D c (C+M+|c|) k both R 0) := by
  let E := lineContact q g rule D c (C+M+|c|) k both R
  let S := lineBall D 0 n
  have hsub : {ω | c+η < (latticeGame q (g ω)).average rule n 0} ≤ᵐ[μ]
      (⋃ y∈S, E y) := by
    filter_upwards [hpay,horder] with ω hp ho hh
    obtain ⟨y,W,hy,hW⟩ := (latticeGame q (g ω)).line_record_contact_abs rule line_distance
      (show 1≤(D:ℝ) by exact_mod_cast hD) hM hC hR (line_move_distance q hmove)
      hp c n 0 ((lt_div_iff₀ (Nat.cast_pos.mpr hn)).mp hh) hsize hk both ho S
      (fun x => lineBall_mem line_distance D 0 x n)
    exact mem_biUnion ((lineBall_mem line_distance D 0 y n).mpr hy) ⟨W,hW⟩
  have hcard : (S.card:ℝ)=2*(D:ℝ)*n+1 := by
    have hh : S.card = 2*(D*n)+1 := by unfold S lineBall; rw [Int.card_Icc]; omega
    rw [hh]; push_cast; ring
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ?_
  apply (measureReal_biUnion_finset_le S E).trans
  apply (Finset.sum_le_sum (fun y (_ : y∈S) => lineContact_shift_bound q g hg hs rule
    hmove c (show 0≤C+M+|c| by positivity) k both hR y)).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul,hcard]

end
end FiniteRange.Games
