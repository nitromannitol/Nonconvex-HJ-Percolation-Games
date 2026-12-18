import FiniteRange.Games.DirectionSign
import FiniteRange.Games.SeparatedCone
import FiniteRange.Games.EscapeProbability

/-! S5: general finite nonnegative generating directions, each with an
exact visit alternative or a two-envelope comparison with a nonzero
common move. Unit zeros force a genuinely available pair with positive
exception loss and zero common tilt. -/

open MeasureTheory
open scoped RealInnerProductSpace

namespace FiniteRange.Games

noncomputable section

variable {Ω I J K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype K] [Nonempty K] {d : ℕ}

theorem continuous_finiteMin_functions {A : Type*} [Fintype A] [Nonempty A]
  (F : A → Space d → ℝ) (hF : ∀ j, Continuous (F j)) :
    Continuous (fun p => finiteMin (fun j => F j p)) := by
  have he : (fun p => finiteMin (fun j => F j p))=(fun p => -finiteMax (fun j => -F j p)) := by
    funext p
    rw [finiteMax_neg,neg_neg]
  rw [he]
  exact (continuous_finiteMax_functions (fun j p => -F j p) (fun j => (hF j).neg)).neg

theorem symbol_continuous (q : I → J → Site d) (rule : Rule) : Continuous (symbol q rule) := by
  let f := fun (i : I) (j : J) (p : Space d) => -linearPotential p (q i j)
  have hf (i : I) (j : J) : Continuous (f i j) := (linearPotential_continuous_slope (q i j)).neg
  have hmaxmin := continuous_finiteMax_functions (fun i p => finiteMin (fun j => f i j p))
    (fun i => continuous_finiteMin_functions (f i) (hf i))
  have hminmax := continuous_finiteMin_functions (fun j p => finiteMax (fun i => f i j p))
    (fun j => continuous_finiteMax_functions (fun i => f i j) (fun i => hf i j))
  cases rule
  · exact hmaxmin
  · exact hminmax
  · exact (hmaxmin.add hminmax).div_const 2

def AvailablePair (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J) (rule : Rule)
    (e v : Site d) (f : SiteVector I J → ℝ) (M : ℝ) (μ : Measure Ω) : Prop :=
  v≠0 ∧ ∀ᵐ ω ∂μ, (latticeGame q (g ω)).PairBounds rule e v (fun x => f (g ω x)) M

theorem general_direction_cone_cover (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (rule : Rule) (e v : K → Site d) (f : K → SiteVector I J → ℝ) {M : ℝ} (hM : 0≤M)
    (hb : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M) (hA : ∀ k, ∀ᵐ ω ∂μ, ∀ x, |f k (g ω x)|≤M)
    (hgen : ∀ z∈moveGroup q, ∃ n : K→ℕ, z=∑ k, n k • e k)
    (hdir : ∀ k, (∃ C, (latticeGame q (fun _ _ _ => 0)).ForcesMinVisit rule 0 (e k) C) ∨
      (∃ C, (latticeGame q (fun _ _ _ => 0)).ForcesMaxVisit rule 0 (-e k) C) ∨
      AvailablePair q g rule (e k) (v k) (f k) M μ)
    (A : ℝ) {L : ℝ} (hL : 0<L) :
    ∃ R : ℝ, 0<R ∧ ∀ p : Space d, p∈moveSpan q → R≤‖p‖ → |symbol q rule p|≤A →
      ∃ k, AvailablePair q g rule (e k) (v k) (f k) M μ ∧
      L≤linearPotential p (e k)-|linearPotential p (v k)| := by
  classical
  let E := ↥(moveSpan q)
  let σ : E → ℝ := fun p => symbol q rule p
  let loss : K → E → ℝ := fun k p => if AvailablePair q g rule (e k) (v k) (f k) M μ then
    linearPotential (p:Space d) (e k)-|linearPotential (p:Space d) (v k)| else 0
  have hσ : Continuous σ := (symbol_continuous q rule).comp continuous_subtype_val
  have hl (k : K) : Continuous (loss k) := by
    by_cases hp : AvailablePair q g rule (e k) (v k) (f k) M μ
    · have he : Continuous (fun p : E => linearPotential (p:Space d) (e k)) :=
        (linearPotential_continuous_slope (e k)).comp continuous_subtype_val
      have hv : Continuous (fun p : E => linearPotential (p:Space d) (v k)) :=
        (linearPotential_continuous_slope (v k)).comp continuous_subtype_val
      have hh : Continuous (fun p : E => linearPotential (p:Space d) (e k)-|linearPotential (p:Space d) (v k)|) := he.sub hv.abs
      simpa [loss,hp] using hh
    · simp [loss,hp,continuous_const]
  have hσhom (p : E) (t : ℝ) (ht : 0≤t) : σ (t • p)=t*σ p := by
    change symbol q rule (t • (p:Space d))=t*symbol q rule p
    exact symbol_homogeneous q rule p ht
  have hhom (k : K) (p : E) (t : ℝ) (ht : 0≤t) : loss k (t • p)=t*loss k p := by
    have h (x : Site d) : linearPotential ((t • p:E):Space d) x=t*linearPotential (p:Space d) x := by
      change ⟪t • (p:Space d),embed x⟫=t*⟪(p:Space d),embed x⟫
      exact real_inner_smul_left _ _ _
    by_cases hp : AvailablePair q g rule (e k) (v k) (f k) M μ
    · simp only [loss,hp,if_true,h,abs_mul,abs_of_nonneg ht]
      ring
    · simp [loss,hp]
  have hzero (p : E) (hp : ‖p‖=1) (hz : σ p=0) : ∃ k, 0<loss k p := by
    have hp₀ : (p:Space d)≠0 := by
      intro he
      change ‖(p:Space d)‖=1 at hp
      rw [he,norm_zero] at hp
      norm_num at hp
    obtain ⟨i,j,hw⟩ := moveSpan_nonzero_projection q p p.property hp₀
    have hwgroup : q i j∈moveGroup q := AddSubgroup.subset_closure ⟨(i,j),rfl⟩
    obtain ⟨k,hk⟩ := positive_generating_direction e (linearPotential (p:Space d)) (q i j) hw
      (fun z hz => hgen z (by rcases hz with rfl|rfl; exact hwgroup; exact (moveGroup q).neg_mem hwgroup))
    let B : ℝ := finiteMax (fun a : I×J => |linearPotential (p:Space d) (q a.1 a.2)|)
    have hB : 0≤B := abs_nonneg _
    have hjump (i : I) (j : J) : |(-linearPotential (p:Space d)) (q i j)|≤B := by
      change |-linearPotential (p:Space d) (q i j)|≤B
      rw [abs_neg]
      exact le_finiteMax (fun a : I×J => |linearPotential (p:Space d) (q a.1 a.2)|) (i,j)
    have hsym : matrixValue rule (fun i j => (-linearPotential (p:Space d)) (q i j))=0 := hz
    have ha : AvailablePair q g rule (e k) (v k) (f k) M μ := by
      rcases hdir k with ⟨C,hmin⟩|⟨C,hmax⟩|ha
      · have hh := min_visit_symbol_negative q (fun _ _ _ => 0) (-linearPotential (p:Space d)) rule hB hjump
          0 (e k) (by simpa using neg_lt_zero.mpr hk) hmin
        rw [hsym] at hh
        linarith
      · have hh := max_visit_symbol_positive q (fun _ _ _ => 0) (-linearPotential (p:Space d)) rule hB hjump
          0 (-e k) (by simpa using hk) hmax
        rw [hsym] at hh
        linarith
      · exact ha
    obtain ⟨ω,hpay,hf,hpair⟩ := (hb.and ((hA k).and ha.2)).exists
    have hh := pure_symbol_pair_bounds q (g ω) rule (e k) (v k) (fun x => f k (g ω x)) hM hpay hf hpair (linearPotential (p:Space d))
    have hv := zero_symbol_common_jump hk hz hh.1 hh.2
    refine ⟨k,?_⟩
    simpa [loss,ha,hv] using hk
  obtain ⟨R,hR,hcover⟩ := compact_escape_cover σ loss hσ hl hσhom hhom hzero A L
  refine ⟨R,hR,?_⟩
  intro p hp hnorm hsymbol
  obtain ⟨k,hk⟩ := hcover (⟨p,hp⟩:E) hnorm hsymbol
  by_cases ha : AvailablePair q g rule (e k) (v k) (f k) M μ
  · exact ⟨k,ha,by simpa [loss,ha] using hk⟩
  · simp [loss,ha] at hk
    linarith

end
end FiniteRange.Games
