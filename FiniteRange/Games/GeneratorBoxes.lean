import FiniteRange.Games.CenteredMarks
import FiniteRange.Games.OnePlayerSpatial

/-! O2: one-sided travel comparisons and two-sided ergodic mark counts
extend proportional uniform convergence by one signed generator.
Induction over a finite generator list covers every coefficient box. -/

open MeasureTheory Filter Topology Set
open scoped Classical

namespace FiniteRange.Games

noncomputable section

variable {X A : Type*} [AddCommGroup X] [DecidableEq X] [Countable X]
variable [Fintype A] [Nonempty A]

def generatorBox (q : A → X) : List A → ℕ → Set X
  | [], _ => {0}
  | i::is, R => {x | ∃ j : ℤ, |j|≤R ∧ ∃ y∈generatorBox q is R, x=y+j • q i}

def badGeneratorBox (q : A → X) (is : List A) (rule : Rule) (D : ℕ) (v : (X → A → ℝ) → ℝ)
    (ε : ℝ) (N : ℕ) (g : X → A → ℝ) : Prop :=
  ∃ n≥N, ∃ y∈generatorBox q is (D*n), ε< |(singlePlayerGame q g).average rule n y-v g|

theorem badGeneratorBox_measurable (q : A → X) (is : List A) (rule : Rule) (D : ℕ)
    (v : (X → A → ℝ) → ℝ) (hv : Measurable v) (ε : ℝ) (N : ℕ) :
    MeasurableSet {g | badGeneratorBox q is rule D v ε N g} := by
  have he : {g | badGeneratorBox q is rule D v ε N g}=
    ⋃ n : ℕ, ⋃ (_ : n≥N), ⋃ y : X, ⋃ (_ : y∈generatorBox q is (D*n)),
      {g : X→A→ℝ | ε< |(singlePlayerGame q g).average rule n y-v g|} := by
    ext g; simp [badGeneratorBox]
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.iUnion
  intro _
  apply MeasurableSet.iUnion
  intro y
  apply MeasurableSet.iUnion
  intro _
  have h : Measurable (fun g : X → A → ℝ => (singlePlayerGame q g).average rule n y) :=
    (measurable_evaluation (I := A) (J := Unit) (fun x i _ => x+q i)
      (fun (g : X → A → ℝ) x i (_ : Unit) => g x i) (by fun_prop) rule 1 1 n y).div_const _
  simpa [Real.norm_eq_abs] using measurableSet_lt (measurable_const (a := ε)) (h.sub hv).norm

theorem generatorBox_step (μ : Measure (X → A → ℝ)) [IsProbabilityMeasure μ]
    (q : A → X) (rule : Rule) (i : A) (is : List A)
    (v : (X → A → ℝ) → ℝ) (hv : Measurable v) {B : ℝ} (hB : 0≤B)
    (hpay : ∀ᵐ g ∂μ, ∀ y a, 0≤g y a∧g y a≤B)
    (hstat : MeasurePreserving (shiftField (q i)) μ μ)
    (hinv : ∀ᵐ g ∂μ, ∀ j : ℤ, v (shiftField (j • q i) g)=v g)
    (hX6 : X6Pointwise μ)
    (hconv : ∀ᵐ g ∂μ, ∀ D : ℕ, ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ y∈generatorBox q is (D*n),
      |(singlePlayerGame q g).average rule n y-v g|≤ε) :
    ∀ᵐ g ∂μ, ∀ D : ℕ, ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ y∈generatorBox q (i::is) (D*n),
      |(singlePlayerGame q g).average rule n y-v g|≤ε := by
  classical
  have hmark (D k : ℕ) : ∀ᵐ g ∂μ, ∀ δ>0, ∃ N : ℕ, ∀ᶠ R : ℕ in atTop,
      ((markedIndices (fun j => badGeneratorBox q is rule D v (1/(k+1:ℕ)) N
        (shiftField (j • q i) g)) R).card:ℝ)≤δ*(R+1) := by
    let ε : ℝ := 1/(k+1:ℕ)
    let mark := badGeneratorBox q is rule D v ε
    apply centered_marks_sparse μ (q i) hstat hX6 mark
      (badGeneratorBox_measurable q is rule D v hv ε)
    · intro N K h g hg
      obtain ⟨n,hn,y,hy,hbad⟩ := hg
      exact ⟨n,h.trans hn,y,hy,hbad⟩
    · filter_upwards [hconv] with g hg
      obtain ⟨N,hN⟩ := hg D ε (by dsimp [ε]; positivity)
      filter_upwards [eventually_ge_atTop N] with K hK
      rintro ⟨n,hn,y,hy,hbad⟩
      exact (not_lt_of_ge (hN n (hK.trans hn) y hy)) hbad
  have hall := ae_all_iff.mpr (fun D => ae_all_iff.mpr (hmark D))
  filter_upwards [hall,hpay,hinv] with g hg hp hi D ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt ((1+B)/ε)
  let a := k+1
  have ha : 0<a := by dsimp [a]; omega
  have haR : (0:ℝ)<a := by exact_mod_cast ha
  let δ : ℝ := 1/(4*(a:ℝ)*(D+2))
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := hg D k δ hδ
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp hN
  refine ⟨max (max N R₀) (2*a),?_⟩
  intro n hn y hy
  obtain ⟨j,hj,z,hz,rfl⟩ := hy
  let R := (D+1)*n
  let r := n/a
  have hr : 0<r := Nat.div_pos (by omega) ha
  have hrn : r≤n := Nat.div_le_self _ _
  have hRn : R₀≤R := by
    have hh : n≤R := by dsimp [R]; nlinarith
    omega
  have hcount := hR₀ R hRn
  let mark := fun j : ℤ => badGeneratorBox q is rule D v (1/(k+1:ℕ)) N (shiftField (j • q i) g)
  change ((markedIndices mark R).card:ℝ)≤δ*(R+1) at hcount
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hnr : (r:ℝ)≤(n:ℝ)/a := by
    apply (le_div_iff₀ haR).mpr
    exact_mod_cast Nat.div_mul_le_self n a
  have hnr' : (n:ℝ)/(2*a)≤r := by
    have hh : n<r*a+a := by
      have h₁ := Nat.mod_lt n ha
      have h₂ := Nat.mod_add_div n a
      dsimp [r] at *
      rw [mul_comm a (n/a)] at h₂
      omega
    apply (div_le_iff₀ (by positivity : 0<(2:ℝ)*a)).mpr
    have hh' : (n:ℝ)≤(r:ℝ)*a+a := by exact_mod_cast hh.le
    have hr' : (1:ℝ)≤r := by exact_mod_cast hr
    nlinarith [mul_le_mul_of_nonneg_right hr' haR.le]
  have hδR : δ*(R+1)≤(n:ℝ)/(2*a) := by
    dsimp [δ,R]
    push_cast
    have h : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    field_simp
    nlinarith
  have hcount' : (markedIndices mark R).card≤r := by exact_mod_cast hcount.trans (hδR.trans hnr')
  obtain ⟨l,s,hl,hjl,hjs,hs,hlo,hhi⟩ := nearby_unmarked mark R (D*n) r j hr
    (by dsimp [R]; nlinarith) hj hcount'
  have htest {l : ℤ} (hl : ¬mark l) :
      |(singlePlayerGame q g).average rule n (z+l • q i)-v g|≤1/(a:ℝ) := by
    apply le_of_not_gt
    intro hbad
    apply hl
    refine ⟨n,by omega,z,hz,?_⟩
    rw [hi l]
    simpa only [Game.average,singlePlayer_total_shift] using hbad
  have hd₁ : ((j-l:ℤ):ℝ)≤(1/(a:ℝ))*n := by
    have hh : ((j-l:ℤ):ℝ)≤r := by exact_mod_cast (show j-l≤(r:ℤ) by omega)
    exact hh.trans (by rw [one_div]; simpa [div_eq_mul_inv,mul_comm] using hnr)
  have hd₂ : ((s-j:ℤ):ℝ)≤(1/(a:ℝ))*n := by
    have hh : ((s-j:ℤ):ℝ)≤r := by exact_mod_cast (show s-j≤(r:ℤ) by omega)
    exact hh.trans (by rw [one_div]; simpa [div_eq_mul_inv,mul_comm] using hnr)
  have h := onePlayer_nearby_mark_squeeze q g rule hp i (show 0<n by omega) z l j s hjl hjs (v g)
    (1/(a:ℝ)) hd₁ hd₂ (htest hlo) (htest hhi)
  apply h.trans
  rw [mul_one_div]
  apply (div_le_iff₀ haR).mpr
  have h := (div_lt_iff₀ hε).mp hk
  dsimp [a]
  push_cast
  nlinarith

end
end FiniteRange.Games
