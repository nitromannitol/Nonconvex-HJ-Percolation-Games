import FiniteRange.Games.Assembly.SaddleCover

/-! S5. Exponential control at every sufficiently large tilt for which
the pure symbol remains bounded, with no steering condition. -/
open MeasureTheory
namespace FiniteRange.Games
noncomputable section
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}

theorem strict_saddle_tail (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    {M : ℝ} (hs : StandingHypotheses μ g M) (rule : Rule) (hz : StrictSaddles q rule)
    (A : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ R C c : ℝ, 0<R ∧ 0<C ∧ 0<c ∧ ∀ p ∈ moveSpan q, R≤‖p‖ → |symbol q rule p|≤A →
      ∃ h : ℝ, ∀ n : ℕ, 0<n → ∀ x : Site d,
      μ.real {ω | ε < |(sampleGame q g ω p).average rule n x-h|}≤C*Real.exp (-c*n) := by
  classical
  let m := fun r : I × J => ∫ ω, g ω 0 r.1 r.2 ∂μ
  have fixed (r : I × J) : ∃ P C c : ℝ, 0≤P ∧ 0<C ∧ 0<c ∧
      ∀ p : Space d, q r.1 r.2 ≠ 0 → SaddleMargin q r.1 r.2 p (M+|m r|+P) →
      ∀ n : ℕ, 0<n → ∀ x : Site d,
      μ.real {ω | ε < |(sampleGame q g ω p).average rule n x-
        (m r-linearPotential p (q r.1 r.2))|}≤C*Real.exp (-c*n) := by
    by_cases hv : q r.1 r.2 = 0
    · exact ⟨0,1,1,le_rfl,one_pos,one_pos,fun _ hn => (hn hv).elim⟩
    let v := q r.1 r.2
    obtain ⟨P,C,c,hP,hC,hc,ht⟩ := lattice_all_word_deviation g hs.measurable hs.stationary
      hs.finiteRange v hv (Function.uncurry q) (fun f => f r.1 r.2)
      ((measurable_pi_apply _).comp (measurable_pi_apply _)) hs.bound_nonneg
      (hs.bounded.mono fun _ h x => h x r.1 r.2) (half_pos hε)
    refine ⟨P,C,c*(ε/2),hP,hC,by positivity,?_⟩
    intro p _ hp n hn x
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [show -(c*(ε/2))*(n:ℝ)= -c*(ε/2*n) by ring]
    refine le_trans ?_ (ht x (ε/2*n) (by positivity))
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hs.bounded] with ω hb hbad
    obtain ⟨w,hw,hu⟩ := saddle_word_bound q g ω rule r.1 r.2 p (m r) M P hb hp
      (integerDot v) n x
    change ε < |(sampleGame q g ω p).total rule n x/n-(m r-linearPotential p v)| at hbad
    rw [div_sub' hn'.ne',abs_div,abs_of_pos hn',lt_div_iff₀ hn'] at hbad
    rw [mul_comm (n:ℝ)] at hbad
    refine ⟨w,lt_of_lt_of_le ?_ hu⟩
    have hlen := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hw) (half_pos hε).le
    linarith only [hlen,hbad]
  choose P C c hP hC hc ht using fixed
  let L := fun r => M+|m r|+P r
  have hl : 0 < finiteMax L+1 := by
    have hp := hP (argmax L)
    unfold finiteMax L
    linarith only [hp,hs.bound_nonneg,abs_nonneg (m (argmax L))]
  obtain ⟨R,hR,hcover⟩ := strict_saddle_cover q rule hz A _ hl
  refine ⟨R,finiteMax C,finiteMin c,hR,hC (argmax C),hc (argmin c),?_⟩
  intro p hp hn ha
  obtain ⟨i,j,hij,hi,hj⟩ := hcover p hp hn ha
  have hL : L (i,j) ≤ finiteMax L + 1 := (le_finiteMax L (i,j)).trans (by linarith)
  have hmargin : SaddleMargin q i j p (L (i,j)) :=
    ⟨fun k hk => hL.trans (hi k hk),fun l hl' => hL.trans (hj l hl')⟩
  refine ⟨_,fun n hn x => (ht (i,j) p hij hmargin n hn x).trans ?_⟩
  apply mul_le_mul (le_finiteMax C (i,j)) _ (Real.exp_pos _).le (hC (argmax C)).le
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (finiteMin_le c (i,j)))
    (Nat.cast_nonneg _))

end
end FiniteRange.Games
