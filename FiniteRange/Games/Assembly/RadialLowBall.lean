import FiniteRange.Games.Assembly.RadialContact
import FiniteRange.Games.Assembly.OrderedNet
import FiniteRange.Games.Assembly.Reflection
import FiniteRange.Games.Assembly.DiscountRate

/-! H11. A genuine high value in the reflected game produces a
radial contact, hence a proportional ball of strictly low original
values at a deterministic shorter age. The center has a linear
distance bound. Stationarity and a fixed net exclude such a ball
under the high-hit hypothesis in LowBall. -/
open MeasureTheory Filter Set Topology FiniteRange.Shared
namespace FiniteRange.Games.TranslateModel
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def RadialContactFailure (P : X→+ℝ) (c b C α Ccenter : ℝ) (e : ℕ→ℝ) (n : ℕ) : Set Ω :=
  {ω | ω∈m.hit P n n (Ioi b) 0 ∧
    ¬ ∃ y, dist y 0≤Ccenter*n ∧ ∃ W : X→ℝ,
      RadialContact (m.game ω) m.rule P W y c (α*n) C (e n)}

def RadialEstimate (P : X→+ℝ) : Prop :=
  ∀ c b : ℝ, c<b → ∃ C α Ccenter : ℝ, 0≤C ∧ 0<α ∧ 0≤Ccenter ∧
    ∃ e : ℕ→ℝ, (∀ n, 0≤e n) ∧ Tendsto (fun n : ℕ => e n/(n:ℝ)) atTop (𝓝 0) ∧
      (vanishing (atTop : Filter ℕ)).small (fun n => μ.real
        (m.RadialContactFailure P c b C α Ccenter e n))

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem radial_lowBall (pos : X→+E) (p : E)
    (hradial : m.reverse.RadialEstimate (projectedPotential pos (-p))) :
    m.LowBall (projectedPotential pos p) := by
  intro h k hk hh
  let V := vanishing (atTop : Filter ℕ)
  let P := projectedPotential pos p
  let Q := projectedPotential pos (-p)
  let c := (-h-k)/2
  let gap := c+k
  have hc : c< -h := by dsimp [c]; linarith only [hk]
  have hgap : 0<gap := by dsimp [gap,c]; linarith only [hk]
  obtain ⟨C,α,Ccenter,hC,hα,hcenter,e,hen,he,hfail⟩ := hradial c (-h) hc
  let κ := α/(4*m.D)
  have hκ : 0<κ := div_pos hα (mul_pos (by norm_num) m.pos)
  let T := fun n : ℕ => ⌊κ*(n:ℝ)⌋₊
  have hT : Tendsto T atTop atTop := (block_age_top hκ).comp tendsto_natCast_atTop_atTop
  let w := min 1 (gap/(8*(C+1)))
  have hw : 0<w := by dsimp [w]; positivity
  have hw' : w≤1 := min_le_left _ _
  have hwidth : 2*C*w≤gap/4 := by
    have hh := (le_div_iff₀ (show 0<8*(C+1) by positivity)).mp (min_le_right 1 (gap/(8*(C+1))))
    change w*(8*(C+1))≤gap at hh
    nlinarith only [hh,hw]
  let A := max w (2*Ccenter/κ)
  have hwA : w≤A := le_max_left _ _
  have hnet := m.hit_net (R:=V) P hw hwA (fun _ => 0) (hh w hw hw')
  have hnetT : ∀ᶠ z in V.good μ, ∀ y, dist y 0≤A*T z.1 →
      ∃ x, dist y x≤2*(w*T z.1) ∧ k≤m.mean P (T z.1) x z.2 := by
    rw [V.eventually_iff μ (P:=fun n ω => ∀ y : X, dist y 0≤A*n →
      ∃ x, dist y x≤2*(w*n) ∧ k≤m.mean P n x ω)] at hnet
    rw [V.eventually_iff μ (P:=fun n ω => ∀ y : X, dist y 0≤A*T n →
      ∃ x, dist y x≤2*(w*T n) ∧ k≤m.mean P (T n) x ω)]
    intro ε hε
    exact hT.eventually (hnet ε hε)
  have hfailGood : ∀ᶠ z in V.good μ,
      z.2∉m.reverse.RadialContactFailure Q c (-h) C α Ccenter e z.1 := by
    rw [V.eventually_iff μ (P:=fun n ω => ω∉m.reverse.RadialContactFailure Q c (-h) C α Ccenter e n)]
    simpa only [not_not,Set.setOf_mem_eq] using hfail
  have hscale : ∀ᶠ n : ℕ in atTop, 0<T n ∧ m.D*T n≤α*(n:ℝ)/4 ∧
      C*e n≤gap*(T n:ℝ)/4 ∧ Ccenter*(n:ℝ)≤A*T n := by
    have hsmall := he.eventually (gt_mem_nhds (show 0<gap*κ/(8*(C+1)) by positivity))
    filter_upwards [hT.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually (block_age_lower hκ),hsmall] with n hT0 hn hf hsmall
    have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
    have hf' : (T n:ℝ)≤κ*n := Nat.floor_le (by positivity)
    have htime : m.D*(T n:ℝ)≤α*n/4 := by
      have hh := mul_le_mul_of_nonneg_left hf' m.pos.le
      have heq : m.D*(κ*n)=α*n/4 := by dsimp [κ]; field_simp [m.pos.ne']
      exact hh.trans_eq heq
    have hsmall' : e n/(n:ℝ)<gap*κ/(8*(C+1)) := hsmall
    have herror := (div_lt_iff₀ hn0).mp hsmall'
    have heq : gap*κ/(8*(C+1))*(n:ℝ)=gap*κ*n/(8*(C+1)) := by ring
    rw [heq] at herror
    have herror' := (lt_div_iff₀ (show 0<8*(C+1) by positivity)).mp herror
    have hCe : C*e n≤gap*(T n:ℝ)/4 := by
      have hh := mul_le_mul_of_nonneg_left hf hgap.le
      nlinarith only [herror',hh,hen n]
    have hcen : Ccenter*(n:ℝ)≤A*T n := by
      have hh := mul_le_mul_of_nonneg_left hf (show 0≤2*Ccenter/κ by positivity)
      have heq : 2*Ccenter/κ*(κ*n/2)=Ccenter*n := by field_simp
      rw [heq] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right w (2*Ccenter/κ)) (Nat.cast_nonneg _))
    exact ⟨hT0,htime,hCe,hcen⟩
  have hscaleGood := V.of_eventually μ (P:=fun n _ => 0<T n ∧ m.D*T n≤α*(n:ℝ)/4 ∧
      C*e n≤gap*(T n:ℝ)/4 ∧ Ccenter*(n:ℝ)≤A*T n)
    (hscale.mono fun n hn (_ : Ω) => hn)
  filter_upwards [hnetT,hfailGood,hscaleGood] with z hnet hfail hscale x hx
  by_contra! hbad
  have hhit : z.2∈m.reverse.hit Q z.1 z.1 (Ioi (-h)) 0 := by
    refine ⟨x,hx,?_⟩
    change -h<m.reverse.mean Q z.1 x z.2
    dsimp [Q,P] at *
    rw [m.reverse_mean,neg_neg]
    linarith only [hbad]
  have hex : ∃ y, dist y 0≤Ccenter*z.1 ∧ ∃ W : X→ℝ,
      RadialContact (m.reverse.game z.2) m.reverse.rule Q W y c (α*z.1) C (e z.1) := by
    by_contra hno
    exact hfail ⟨hhit,hno⟩
  obtain ⟨y,hy,W,H⟩ := hex
  obtain ⟨v,hv,hval⟩ := hnet y (hy.trans hscale.2.2.2)
  have hlo := H.high_ball m.one_le hC hα (Nat.cast_nonneg _) hw hw' hgap m.reverse.jump
    hscale.1 hscale.2.1 hwidth hscale.2.2.1 v (by rwa [dist_comm])
  change c-gap<m.reverse.mean Q (T z.1) v z.2 at hlo
  dsimp [Q,P] at hlo hval
  rw [m.reverse_mean,neg_neg] at hlo
  dsimp [gap] at hlo
  linarith only [hlo,hval]

end
end FiniteRange.Games.TranslateModel
