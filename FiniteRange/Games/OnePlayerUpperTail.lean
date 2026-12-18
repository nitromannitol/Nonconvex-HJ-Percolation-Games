import FiniteRange.Games.CubeReconstruction
import FiniteRange.Games.CanonicalField
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! O2: positive-rank one-player upper deviations. Charge cycles by a
value strictly above the limit, erase them and average over shifted
cube masks. Domination gives a sublinear mean for every masked maximum,
and the checked independent-core X15 estimate gives an exponential tail. -/

open MeasureTheory Filter Topology ProbabilityTheory

namespace FiniteRange.Games

noncomputable section

universe u

variable {Ω : Type*} {A : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype A] [Nonempty A] {d : ℕ}

theorem simpleValue_measurable (q : A → Site d) (g : Ω → Site d → A → ℝ)
    (hg : Measurable g) (x : Site d) (n : ℕ) :
    Measurable (fun ω => simpleValue q (g ω) x n) := by
  apply measurable_finiteMax
  intro w
  exact pathReward_measurable q g hg x w

theorem simpleValue_adjusted_range (q : A → Site d) (g : Site d → A → ℝ) {B c : ℝ}
    (hB : 0≤B) (hc : 0≤c) (hpay : ∀ x i, 0≤g x i∧g x i≤B) (x : Site d) (n : ℕ) :
    0≤simpleValue q (fun y a => g y a-c) x n ∧ simpleValue q (fun y a => g y a-c) x n≤B*n := by
  refine ⟨simpleValue_nonneg _ _ _ _,?_⟩
  obtain ⟨w,hw,_,he⟩ := simpleValue_attained q (fun y a => g y a-c) x n
  rw [← he,pathReward_adjust]
  have hh : (w.length:ℝ)≤n := by exact_mod_cast hw
  nlinarith [(pathReward_bound q g hpay x w).2,mul_nonneg hc (Nat.cast_nonneg (α := ℝ) w.length),
    mul_le_mul_of_nonneg_left hh hB]

theorem simpleValue_mean_sublinear (q : A → Site d) (g : Ω → Site d → A → ℝ)
    (hg : Measurable g) {B c v : ℝ} (hB : 0≤B) (hc : 0≤c) (hv : v<c)
    (hpay : ∀ᵐ ω ∂μ, ∀ y i, 0≤g ω y i∧g ω y i≤B) (rule : Rule) (x : Site d)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => (singlePlayerGame q (g ω)).average rule n x) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => (∫ ω, simpleValue q (fun y a => g ω y a-c) x n ∂μ)/n) atTop (𝓝 0) := by
  let F (n : ℕ) (ω : Ω) := simpleValue q (fun y a => g ω y a-c) x n/n
  have hF (n : ℕ) : Measurable (F n) := (simpleValue_measurable q _
    (measurable_pi_iff.mpr fun y => measurable_pi_iff.mpr fun a =>
      (((measurable_pi_apply a).comp ((measurable_pi_apply y).comp hg))).sub_const c) x n).div_const _
  have hb (n : ℕ) : ∀ᵐ ω ∂μ, ‖F n ω‖≤B := by
    filter_upwards [hpay] with ω hω
    have hh := simpleValue_adjusted_range q (g ω) hB hc hω x n
    change ‖simpleValue q (fun y a => g ω y a-c) x n/n‖≤B
    rw [Real.norm_of_nonneg (div_nonneg hh.1 (Nat.cast_nonneg _))]
    by_cases hn : n=0
    · simp [hn,hB]
    · exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr hh.2
  have hconv : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 0) :=
    hlim.mono fun ω hω => simpleValue_sublinear q (g ω) rule x v c hv hω
  have h := tendsto_integral_of_dominated_convergence (fun _ : Ω => B)
    (fun n => (hF n).aemeasurable.aestronglyMeasurable) (integrable_const B) hb hconv
  simpa only [F,integral_div,integral_zero] using h

theorem onePlayer_upper_tail_at_site (q : A → Site d) (g : Ω → Site d → A → ℝ)
    (hg : Measurable g) (hd : 0<d) {B v : ℝ} (hB : 0<B) (hv : 0≤v)
    (hpay : ∀ᵐ ω ∂μ, ∀ y i, 0≤g ω y i∧g ω y i≤B) (rule : Rule)
    (hdep : FiniteRangeDependence (fun x y => dist (embed x) (embed y)) μ
      (fun ω x i (_ : Unit) => g ω x i))
    (hlim : ∀ᵐ ω ∂μ, ∀ x,
      Tendsto (fun n => (singlePlayerGame q (g ω)).average rule n x) atTop (𝓝 v))
    (hX15 : X15SelfBounding.{0,u} μ) (x : Site d) {ε : ℝ} (hε : 0<ε) :
    ∃ k C : ℝ, 0<k ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop,
      μ.real {ω | v+ε<(singlePlayerGame q (g ω)).average rule n x}≤C*Real.exp (-k*n) := by
  classical
  obtain ⟨ρ,hρ,hdep⟩ := hdep
  obtain ⟨w,hw⟩ := exists_nat_gt ρ
  obtain ⟨l,hl⟩ := exists_nat_gt (max (w:ℝ) (4*B*d*w/ε))
  have hl' : 0<l := by exact_mod_cast (show 0<(l:ℝ) from lt_of_le_of_lt (by positivity : 0≤max (w:ℝ) _) hl)
  have hwl : w≤l := by exact_mod_cast (le_of_lt ((le_max_left _ _).trans_lt hl))
  have hlR : 0<(l:ℝ) := by exact_mod_cast hl'
  have hεl : B*d*w/l≤ε/4 := by
    apply (div_le_iff₀ hlR).mpr
    have hh := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hl)
    linarith
  letI : Nonempty (Fin l) := ⟨⟨0,hl'⟩⟩
  let c := v+ε/4
  let k := ε^2/(32*B^2*(l^d:ℕ))
  let C : ℝ := (l^d:ℕ)
  refine ⟨k,C,by dsimp [k]; positivity,by dsimp [C]; positivity,?_⟩
  let Z (n : ℕ) (ω : Ω) := simpleValue q (fun y a => g ω y a-c) x n
  let Y (n : ℕ) (s : Fin d → Fin l) (ω : Ω) := simpleValue q (fun y a => cubeMasked l w s (g ω) y a-c) x n
  have hc : 0≤c := by dsimp [c]; positivity
  have hZ := simpleValue_mean_sublinear q g hg hB.le hc (show v<c by dsimp [c]; linarith) hpay rule x
    (hlim.mono fun _ h => h x)
  have hmean := (tendsto_order.mp hZ).2 (ε/4) (by positivity)
  filter_upwards [hmean,eventually_ge_atTop 1] with n hn hn₁
  have hn' : 0<n := by omega
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn'
  have hmn : (∫ ω, Z n ω ∂μ)≤ε/4*n := ((div_lt_iff₀ hnR).mp hn).le
  have hZi : Integrable (Z n) μ := Integrable.of_mem_Icc 0 (B*n)
    (simpleValue_measurable q _ (measurable_pi_iff.mpr fun y => measurable_pi_iff.mpr fun a =>
      (((measurable_pi_apply a).comp ((measurable_pi_apply y).comp hg))).sub_const c) x n).aemeasurable
    (hpay.mono fun ω hω => simpleValue_adjusted_range q (g ω) hB.le hc hω x n)
  have hYi (s : Fin d → Fin l) : Integrable (Y n s) μ := Integrable.of_mem_Icc 0 (B*n)
    (cubeMasked_simpleValue_measurable q g hg l w s c x n).aemeasurable
    (hpay.mono fun ω hω => simpleValue_adjusted_range q _ hB.le hc
      (fun y a => ⟨(cubeMasked_bounds l w s (g ω) hB.le hω y a).1,
        (cubeMasked_bounds l w s (g ω) hB.le hω y a).2.2⟩) x n)
  have hmeanY (s : Fin d → Fin l) : (∫ ω, Y n s ω ∂μ)≤ε/4*n :=
    (integral_mono_ae (hYi s) hZi (hpay.mono fun ω hω =>
      cubeMasked_simpleValue_le q (g ω) hB.le hω c l w s x n)).trans hmn
  let E (s : Fin d → Fin l) := {ω | (∫ ω', Y n s ω' ∂μ)+ε/4*n≤Y n s ω}
  have hsub : ∀ᵐ ω ∂μ, ω∈{ω | v+ε<(singlePlayerGame q (g ω)).average rule n x} →
      ω∈⋃ s, E s := by
    filter_upwards [hpay,hlim] with ω hp hω hbad
    have hcycle (y : Site d) (w : List A) (hw : pathDisplacement q w=0) :=
      cycle_mean_bound q (g ω) rule y v (hω y) w hw
    have hz := simpleValue_dominates q (g ω) rule v (ε/4) (by positivity) hcycle x n
    change v+ε<(singlePlayerGame q (g ω)).total rule n x/n at hbad
    have hbad' := (lt_div_iff₀ hnR).mp hbad
    have hlarge : 3*ε/4*n<Z n ω := by dsimp [Z,c]; linarith
    obtain ⟨s,hs⟩ := cubeMasked_some_phase q (g ω) hB.le hp c hd l w hl' hwl x n
    have hs' : Z n ω-Y n s ω≤ε/4*n := hs.trans (mul_le_mul_of_nonneg_right hεl (Nat.cast_nonneg _))
    exact Set.mem_iUnion.mpr ⟨s,by change (∫ ω', Y n s ω' ∂μ)+ε/4*n≤Y n s ω; linarith [hmeanY s]⟩
  have ht (s : Fin d → Fin l) : μ.real (E s)≤Real.exp (-k*n) := by
    apply (cubeMasked_simpleValue_tail q g hg hB hpay hdep l w hl' (by linarith [hw])
      s c hc x n hn' hX15 (ε/4*n) (by positivity)).trans_eq
    congr 1
    dsimp [k]
    field_simp
    ring
  calc
    _ ≤ μ.real (⋃ s, E s) := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ ∑ s, μ.real (E s) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _s : Fin d → Fin l, Real.exp (-k*n) := Finset.sum_le_sum (fun s _ => ht s)
    _ = _ := by simp [C,Fintype.card_fun]

end
end FiniteRange.Games
