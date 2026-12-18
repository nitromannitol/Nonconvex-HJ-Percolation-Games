import FiniteRange.Games.EscapeWords
import FiniteRange.Games.PairTilt
import FiniteRange.Games.WordStationary

/-! S5: a positively projected comparison direction near a symbol zero
has exponentially accurate finite-horizon values at all sufficiently
large tilts inside its cone. -/

open MeasureTheory ProbabilityTheory

namespace FiniteRange.Games

noncomputable section

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable {d : ℕ}

/-- The probability bound depends on the word accuracy and the field,
not on the magnitude of the tilt. Sufficient scalar directional losses
pay for every exceptional departure in both envelopes. -/
theorem cone_escape_tail (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (hg : Measurable g) (hs : Stationary μ g)
    (hd : FiniteRangeDependence (fun x y => dist (embed x) (embed y)) μ g)
    (rule : Rule) (e v : Site d) (hv : v≠0)
    (f : SiteVector I J → ℝ) (hf : Measurable f) {M : ℝ} (hM : 0≤M)
    (hb : ∀ᵐ ω ∂μ, ∀ x, |f (g ω x)|≤M)
    (hpair : ∀ᵐ ω ∂μ, (latticeGame q (g ω)).PairBounds rule e v (fun x => f (g ω x)) M)
    {η : ℝ} (hη : 0<η) :
    ∃ P C c : ℝ, 0≤P ∧ 0<C ∧ 0<c ∧
      ∀ p : Space d, M+P+|∫ ω', f (g ω' 0) ∂μ|+|linearPotential p v|≤linearPotential p e →
      ∀ x : Site d, ∀ n : ℕ, ∀ b≥0,
      μ.real {ω | η*n+b < |(sampleGame q g ω p).total rule n x-
        ((∫ ω',f (g ω' 0) ∂μ)-linearPotential p v)*n|} ≤ C*Real.exp (-c*b) := by
  let mean := ∫ ω', f (g ω' 0) ∂μ
  choose R C c hR hC hc htail using fun left : Bool =>
    lattice_all_word_deviation g hg hs hd v hv (fun _ : Unit => if left then e else -e) f hf hM hb hη
  let P := max (R true) (R false)
  let C' := C true+C false
  let c' := min (c true) (c false)
  refine ⟨P,C',c',le_trans (hR true) (le_max_left _ _),add_pos (hC true) (hC false),
    lt_min (hc true) (hc false),?_⟩
  intro p hp x n b hb'
  let E (left : Bool) : Set Ω := {ω | ∃ w : List (Option Unit),
    η*(ordinarySites x (countedWord v (fun _ : Unit => if left then e else -e) w)).length+
    R left*wordExceptions (heightWord (integerDot v) (countedWord v (fun _ : Unit => if left then e else -e) w))+b <
    |((ordinarySites x (countedWord v (fun _ : Unit => if left then e else -e) w)).map
      (fun y => f (g ω y)-mean)).sum|}
  have htail' (left : Bool) : μ.real (E left)≤C left*Real.exp (-c'*b) := by
    apply (htail left x b hb').trans
    apply mul_le_mul_of_nonneg_left _ (hC left).le
    apply Real.exp_le_exp.mpr
    have hh : c'≤c left := by cases left; exact min_le_right _ _; exact min_le_left _ _
    nlinarith
  have hsub : ∀ᵐ ω ∂μ, (η*n+b < |(sampleGame q g ω p).total rule n x-
      (mean-linearPotential p v)*n|) → ω∈⋃ left,E left := by
    filter_upwards [hpair] with ω hpair hbad
    by_contra! hnone
    have hwords (left : Bool) (w : List Bool) :
        |((ordinarySites x (simpleWord v (if left then e else -e) w)).map
          (fun y => f (g ω y)-mean)).sum|≤η*(ordinarySites x (simpleWord v (if left then e else -e) w)).length+
        P*wordExceptions (heightWord (integerDot v) (simpleWord v (if left then e else -e) w))+b := by
      have hp' : R left≤P := by cases left; exact le_max_right _ _; exact le_max_left _ _
      rw [simpleWord_as_counted]
      by_contra! hh
      have ht : ω∈E left := ⟨w.map (fun r => if r then none else some ()),(by gcongr : _≤_).trans_lt hh⟩
      exact hnone (Set.mem_iUnion.mpr ⟨left,ht⟩)
    let G := (latticeGame q (g ω)).tilt (linearPotential p)
    have he : G=sampleGame q g ω p := by
      change Game.mk (fun x i j => g ω x i j-(linearPotential p (x+q i j)-linearPotential p x))
        (fun x i j => x+q i j) = Game.mk (fun x i j => g ω x i j-linearPotential p (q i j))
        (fun x i j => x+q i j)
      congr 1
      funext x i j
      rw [map_add,add_sub_cancel_left]
    have henv := pair_tilt_envelopes q (g ω) rule e v (fun x => f (g ω x)) M hpair (linearPotential p)
    have hlow : mean-linearPotential p v+P≤ -M+linearPotential p e := by
      linarith [le_abs_self mean,neg_le_abs (linearPotential p v)]
    have hhigh : M-linearPotential p e≤mean-linearPotential p v-P := by
      linarith [neg_le_abs mean,le_abs_self (linearPotential p v)]
    have h := G.escape_from_word_estimates rule e v (fun y => f (g ω y)-linearPotential p v)
      (-M+linearPotential p e) (M-linearPotential p e) (mean-linearPotential p v) η P b
      hη.le hlow hhigh henv (integerDot v) n x (by
        intro e' he' w
        have he₁ : (fun y => f (g ω y)-linearPotential p v-(mean-linearPotential p v)) =
            fun y => f (g ω y)-mean := by funext y; ring
        rw [he₁]
        rcases (by simpa using he' : e'=e ∨ e'= -e) with rfl|rfl
        · exact hwords true w
        · exact hwords false w)
    rw [he] at h
    linarith
  have hmeasure := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  calc
    _ ≤ μ.real (⋃ left,E left) := hmeasure
    _ ≤ ∑ left : Bool, μ.real (E left) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ left : Bool, C left*Real.exp (-c'*b) := Finset.sum_le_sum (fun left _ => htail' left)
    _ = _ := by simp [C',Fintype.sum_bool]; ring

end
end FiniteRange.Games
