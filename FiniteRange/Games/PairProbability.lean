import FiniteRange.Games.PairWords
import FiniteRange.Games.PairTilt
import FiniteRange.Games.WordStationary

/-! S4: quantitative ordered two-start estimate for actual stationary
site fields. The deviation event controls all lengths and both traces,
so it is independent of the tilt, the horizon, and the pair selected
by the environment. -/

open MeasureTheory ProbabilityTheory

namespace FiniteRange.Games

noncomputable section

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable {d : ℕ}

/-- All-word errors for the two possible comparison traces at a site. -/
def pairBad (g : Ω → PayoffField (Site d) I J) (f : SiteVector I J → ℝ) (mean : ℝ)
    (e v : Site d) (η P b : ℝ) (x : Site d) : Set Ω :=
  {ω | ∃ left : Bool, ∃ w : List PairStep,
      η*ordinaryCount w+P*exceptionCount w+b <
        |pairWordSum (fun y => f (g ω y)-mean) e v left w x|}

/-- One site controls comparison words for either trace. The constants
are uniform in the site and additive error threshold. -/
theorem pairBad_tail (g : Ω → PayoffField (Site d) I J) (hg : Measurable g)
    (hs : Stationary μ g) (hd : FiniteRangeDependence (fun x y => dist (embed x) (embed y)) μ g)
    (f : SiteVector I J → ℝ) (hf : Measurable f) {M : ℝ} (hM : 0≤M)
    (hb : ∀ᵐ ω ∂μ, ∀ x, |f (g ω x)|≤M)
    (e v : Site d) (hv : v≠0) {η : ℝ} (hη : 0<η) :
    ∃ P C c : ℝ, 0≤P ∧ 0<C ∧ 0<c ∧ ∀ x : Site d, ∀ b≥0,
      μ.real (pairBad g f (∫ ω',f (g ω' 0) ∂μ) e v η P b x) ≤ C*Real.exp (-c*b) := by
  let mean := ∫ ω', f (g ω' 0) ∂μ
  choose P C c hP hC hc htail using fun left : Bool =>
    lattice_all_word_deviation g hg hs hd v hv (pairException e left) f hf hM hb hη
  let P' := max (P true) (P false)
  let C' := C true+C false
  let c' := min (c true) (c false)
  refine ⟨P',C',c',le_trans (hP true) (le_max_left _ _),add_pos (hC true) (hC false),
    lt_min (hc true) (hc false),?_⟩
  intro x b hb'
  let E (left : Bool) : Set Ω := {ω | ∃ w : List (Option Bool),
    η*(ordinarySites x (countedWord v (pairException e left) w)).length+
    P left*wordExceptions (heightWord (integerDot v) (countedWord v (pairException e left) w))+b <
    |((ordinarySites x (countedWord v (pairException e left) w)).map
      (fun y => f (g ω y)-mean)).sum|}
  have hsub : pairBad g f mean e v η P' b x ⊆ ⋃ left,E left := by
    rintro ω ⟨left,w,hw⟩
    refine Set.mem_iUnion.mpr ⟨left,w.map pairLetter,?_⟩
    rw [pair_word_sum,pair_word_ordinary_count,pair_word_exception_count]
    have hp : P left≤P' := by cases left; exact le_max_right _ _; exact le_max_left _ _
    exact (by gcongr : η*ordinaryCount w+P left*exceptionCount w+b≤η*ordinaryCount w+P'*exceptionCount w+b).trans_lt hw
  have htail' (left : Bool) : μ.real (E left) ≤ C left*Real.exp (-c'*b) := by
    apply (htail left x b hb').trans
    apply mul_le_mul_of_nonneg_left _ (hC left).le
    apply Real.exp_le_exp.mpr
    have hh : c'≤c left := by cases left; exact min_le_right _ _; exact min_le_left _ _
    nlinarith
  calc
    _ ≤ μ.real (⋃ left,E left) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ left, μ.real (E left) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ left : Bool, C left*Real.exp (-c'*b) := Finset.sum_le_sum (fun left _ => htail' left)
    _ = _ := by simp [C',Fintype.sum_bool]; ring

/-- On the actual good event at the two starts, all tilted finite-horizon
ordered comparisons hold simultaneously, with constants depending only
on the reward bound and the displacement size in the tilt. -/
theorem pairGood_ordered_comparison (q : I → J → Site d)
    (g : Ω → PayoffField (Site d) I J) (f : SiteVector I J → ℝ) (mean : ℝ)
    (rule : Rule) (e v : Site d) {M : ℝ} (hM : 0≤M) (ω : Ω)
    (hpay : ∀ x i j, |g ω x i j|≤M)
    (hpair : (latticeGame q (g ω)).PairBounds rule e v (fun x => f (g ω x)) M)
    (p : Space d) {B : ℝ} (hB : M+|linearPotential p e|≤B)
    (hBq : ∀ i j, M+|linearPotential p (q i j)|≤B)
    (n m : ℕ) (x : Site d) {η P b : ℝ} (hη : 0≤η) (hP : 0≤P)
    (hx : ω∉pairBad g f mean e v η P b x)
    (hy : ω∉pairBad g f mean e v η P b (x+m • e)) :
    (sampleGame q g ω p).total rule n x-(sampleGame q g ω p).total rule n (x+m • e) ≤
      2*η*n+(2*P+2*B)*m+2*b := by
  let G := (latticeGame q (g ω)).tilt (linearPotential p)
  have he : G=sampleGame q g ω p := by
    change Game.mk (fun x i j => g ω x i j-(linearPotential p (x+q i j)-linearPotential p x))
      (fun x i j => x+q i j) = Game.mk (fun x i j => g ω x i j-linearPotential p (q i j))
      (fun x i j => x+q i j)
    congr 1
    funext x i j
    rw [map_add,add_sub_cancel_left]
  rw [← he]
  have hp := pair_tilt_bounds q (g ω) rule e v (fun x => f (g ω x)) M B hpair
    (linearPotential p) hB
  have hB₀ : 0≤B := (add_nonneg hM (abs_nonneg _)).trans hB
  have hBound (x : Site d) (i : I) (j : J) : |G.reward x i j|≤B := by
    rw [he]
    change |g ω x i j-linearPotential p (q i j)|≤B
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact (add_le_add_left (hpay x i j) _).trans (hBq i j))
  have hread : (fun x => f (g ω x)-linearPotential p v-(mean-linearPotential p v)) =
      (fun x => f (g ω x)-mean) := by funext x; ring
  apply G.pair_comparison_of_word_bounds rule e v (fun x => f (g ω x)-linearPotential p v)
    (mean-linearPotential p v) B hB₀ hBound hp n m x hη hP
  · intro w
    rw [hread]
    exact le_of_not_gt (fun hh => hx ⟨true,w,hh⟩)
  · intro w
    rw [hread]
    exact le_of_not_gt (fun hh => hy ⟨false,w,hh⟩)

end
end FiniteRange.Games
