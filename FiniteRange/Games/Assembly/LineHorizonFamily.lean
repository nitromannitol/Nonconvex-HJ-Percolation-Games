import FiniteRange.Games.Assembly.LineRootLaw
import FiniteRange.Games.LineProfiles

/-! L5. Index actual integer-age totals and their finite extrema by
positive rational reciprocal scales. The normalization is exact and the
one-sided cost is preserved under the scale factor. -/
open Filter Topology MeasureTheory
namespace FiniteRange.Games
noncomputable section

def lineAge (θ : ℚ) : ℕ := ⌈1/(θ:ℝ)⌉₊

def lineAgeScale (θ : ℚ) : ℝ := (θ:ℝ)*(lineAge θ:ℝ)

theorem lineAge_pos {θ : ℚ} (hθ : 0<θ) : 0<lineAge θ := by
  have hr : 0<(θ:ℝ) := by exact_mod_cast hθ
  have hh : 1/(θ:ℝ)≤(lineAge θ:ℝ) := Nat.le_ceil _
  by_contra! he
  have hz : lineAge θ=0 := by omega
  rw [hz,Nat.cast_zero] at hh
  exact (div_pos one_pos hr).not_ge hh

theorem lineAgeScale_one {θ : ℚ} (hθ : 0<θ) : 1≤lineAgeScale θ := by
  have hr : 0<(θ:ℝ) := by exact_mod_cast hθ
  have hh : 1/(θ:ℝ)≤(lineAge θ:ℝ) := Nat.le_ceil _
  simpa only [lineAgeScale,mul_comm] using (div_le_iff₀ hr).mp hh

theorem lineAgeScale_two {θ : ℚ} (hθ : 0<θ) (hθ' : (θ:ℝ)≤1) :
    lineAgeScale θ≤2 := by
  have hr : 0<(θ:ℝ) := by exact_mod_cast hθ
  have hh : (lineAge θ:ℝ)<1/(θ:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have h := mul_le_mul_of_nonneg_left hh.le hr.le
  rw [mul_add,mul_one,mul_one_div_cancel hr.ne'] at h
  unfold lineAgeScale
  linarith only [h,hθ']

theorem lineAge_reciprocal (n : ℕ) (hn : 0<n) : lineAge (1/(n:ℚ))=n := by
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  unfold lineAge
  push_cast
  have he : (1:ℝ)/(1/(n:ℝ))=(n:ℝ) := by field_simp [hn']
  rw [he]
  exact Nat.ceil_natCast n

theorem lineAge_top {θ : ℕ→ℚ} (hp : ∀ j, 0<θ j)
    (ht : Tendsto (fun j => (θ j:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j => lineAge (θ j)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [ht.eventually (gt_mem_nhds (show 0<1/((N:ℝ)+1) by positivity))] with j hj
  have hθ : 0<(θ j:ℝ) := by exact_mod_cast hp j
  have h := (lt_div_iff₀ (show 0<(N:ℝ)+1 by positivity)).mp hj
  have h' : (N:ℝ)+1<1/(θ j:ℝ) := (lt_div_iff₀ hθ).mpr (by linarith only [h])
  have ha : 1/(θ j:ℝ)≤(lineAge (θ j):ℝ) := Nat.le_ceil _
  exact_mod_cast (show (N:ℝ)≤(lineAge (θ j):ℝ) by linarith only [h',ha])

variable {Ω : Type*}

def lineAgeFamily (F : ℕ→Ω→ℤ→ℝ) (θ : ℚ) (ω : Ω) (x : ℤ) : ℝ :=
  F (lineAge θ) ω x / lineAgeScale θ

theorem lineAgeFamily_normalized (F : ℕ→Ω→ℤ→ℝ) {θ : ℚ} (hθ : 0<θ)
    (ω : Ω) (x : ℤ) :
    (θ:ℝ)*lineAgeFamily F θ ω x=F (lineAge θ) ω x/(lineAge θ:ℝ) := by
  have hr : (θ:ℝ)≠0 := by exact_mod_cast hθ.ne'
  have hn : (lineAge θ:ℝ)≠0 := by exact_mod_cast (lineAge_pos hθ).ne'
  unfold lineAgeFamily lineAgeScale
  field_simp [hr,hn]

theorem lineAgeFamily_cost (F : ℕ→Ω→ℤ→ℝ) {θ : ℚ} (hθ : 0<θ)
    (ω : Ω) (x y : ℤ) {K : ℝ} (hK : 0≤K)
    (hcost : F (lineAge θ) ω x-F (lineAge θ) ω y≤K) :
    lineAgeFamily F θ ω x-lineAgeFamily F θ ω y≤K := by
  unfold lineAgeFamily
  rw [← sub_div]
  have hs := lineAgeScale_one hθ
  exact (div_le_iff₀ (zero_lt_one.trans_le hs)).mpr
    (hcost.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs hK))

theorem lineAgeFamily_unscale_root (F : ℕ→Ω→ℤ→ℝ) {θ : ℚ} (hθ : 0<θ)
    (hθ' : (θ:ℝ)≤1) (ω : Ω) (x y : ℤ) {η ε : ℝ} (hε : 0≤ε)
    (hpay : (θ:ℝ)*lineAgeFamily F θ ω y < -2*η)
    (hleft : -ε*((y-x:ℤ):ℝ)≤lineAgeFamily F θ ω x-lineAgeFamily F θ ω y)
    (hx : x≤y) :
    F (lineAge θ) ω y≤ -2*η*(lineAge θ:ℝ) ∧
      -(2*ε)*((y-x:ℤ):ℝ)≤F (lineAge θ) ω x-F (lineAge θ) ω y := by
  have hn : 0<(lineAge θ:ℝ) := by exact_mod_cast lineAge_pos hθ
  rw [lineAgeFamily_normalized F hθ] at hpay
  have h₁ := (div_lt_iff₀ hn).mp hpay
  have hs := lineAgeScale_one hθ
  have hs' := lineAgeScale_two hθ hθ'
  unfold lineAgeFamily at hleft
  rw [← sub_div,le_div_iff₀ (zero_lt_one.trans_le hs)] at hleft
  have hh : 0≤ε*((y-x:ℤ):ℝ) := mul_nonneg hε (by exact_mod_cast sub_nonneg.mpr hx)
  have he := mul_le_mul_of_nonneg_left hs' hh
  constructor
  · exact h₁.le
  · nlinarith only [hleft,he]

variable [MeasurableSpace Ω] {μ : Measure Ω} {I J : Type*}
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem lineAgeFamily_laws (F : ℕ→Ω→ℤ→ℝ) (shift : ℤ→Ω→Ω)
    {M : ℝ} (_hM : 0≤M)
    (hmeas : ∀ n x, Measurable (fun ω => F n ω x))
    (hstat : ∀ᵐ ω ∂μ, ∀ n k x, F n (shift k ω) x=F n ω (x+k))
    (hbound : ∀ᵐ ω ∂μ, ∀ n x, |F n ω x|≤M*n) :
    (∀ θ : ℚ, 0<θ → ∀ x, AEMeasurable (fun ω => lineAgeFamily F θ ω x) μ) ∧
    (∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ k x,
      lineAgeFamily F θ (shift k ω) x=lineAgeFamily F θ ω (x+k)) ∧
    ∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ x, |(θ:ℝ)*lineAgeFamily F θ ω x|≤M := by
  refine ⟨fun θ _ x => ((hmeas (lineAge θ) x).div_const _).aemeasurable,?_,?_⟩
  · filter_upwards [hstat] with ω hw θ _ k x
    change F (lineAge θ) (shift k ω) x / _ = F (lineAge θ) ω (x+k) / _
    rw [hw]
  · filter_upwards [hbound] with ω hw θ hθ x
    have hn : 0<(lineAge θ:ℝ) := by exact_mod_cast lineAge_pos hθ
    rw [lineAgeFamily_normalized F hθ,abs_div,abs_of_pos hn,div_le_iff₀ hn]
    exact hw _ _

theorem lattice_total_laws (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (rule : Rule)
    (shift : ℤ→Ω→Ω) {M : ℝ} (hg : Measurable g)
    (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    (hstat : ∀ᵐ ω ∂μ, ∀ k x i j, g (shift k ω) x i j=g ω (x+k) i j) :
    (∀ n x, Measurable (fun ω => (latticeGame q (g ω)).total rule n x)) ∧
    (∀ᵐ ω ∂μ, ∀ n k x, (latticeGame q (g (shift k ω))).total rule n x=
      (latticeGame q (g ω)).total rule n (x+k)) ∧
    ∀ᵐ ω ∂μ, ∀ n x, |(latticeGame q (g ω)).total rule n x|≤M*n := by
  refine ⟨fun n x => measurable_evaluation (fun x i j => x+q i j) g hg rule 1 1 n x,?_,?_⟩
  · filter_upwards [hstat] with ω hw n k x
    have he : g (shift k ω)=fun y => g ω (y+k) := by funext y i j; exact hw k y i j
    rw [he,Game.total,Game.total,lattice_shift_evaluation]
  · filter_upwards [hpay] with ω hw n x
    exact (latticeGame q (g ω)).total_bound rule hw n x

/-- Finite extrema inherit shift covariance and measurability from the entire
finite-age vector. Absolute value is bounded by the corresponding total drift. -/
theorem line_extrema_laws (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (rule : Rule)
    (shift : ℤ→Ω→Ω) {M c : ℝ} (hM : 0≤M) (hg : Measurable g)
    (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    (hstat : ∀ᵐ ω ∂μ, ∀ k x i j, g (shift k ω) x i j=g ω (x+k) i j) :
    let P := fun n ω x => (latticeGame q (g ω)).peakProfile rule c n x
    let Q := fun n ω x => (latticeGame q (g ω)).troughProfile rule c n x
    (∀ n x, Measurable (fun ω => P n ω x)) ∧
    (∀ n x, Measurable (fun ω => Q n ω x)) ∧
    (∀ᵐ ω ∂μ, ∀ n k x, P n (shift k ω) x=P n ω (x+k) ∧
      Q n (shift k ω) x=Q n ω (x+k)) ∧
    ∀ᵐ ω ∂μ, ∀ n x, |P n ω x|≤(M+|c|)*n ∧ |Q n ω x|≤(M+|c|)*n := by
  obtain ⟨hmeas,hstat,hbound⟩ := lattice_total_laws q g rule shift hg hpay hstat
  refine ⟨fun n x => measurable_finiteMax (fun i => (hmeas (i:Fin (n+1)).val x).sub_const _),
    fun n x => measurable_finiteMin (fun i => (hmeas (i:Fin (n+1)).val x).sub_const _),?_,?_⟩
  · filter_upwards [hstat] with ω hw n k x
    constructor <;> simp only [Game.peakProfile,Game.troughProfile,hw]
  · filter_upwards [hbound] with ω hw n x
    let f := fun i : Fin (n+1) => (latticeGame q (g ω)).total rule i.val x-c*i.val
    have hf (i : Fin (n+1)) : |f i|≤(M+|c|)*(n:ℝ) := by
      have hh := abs_sub ((latticeGame q (g ω)).total rule i.val x) (c*i.val)
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) i.val)] at hh
      have hi : (i.val:ℝ)≤n := by exact_mod_cast (show i.val≤n by omega)
      change |f i|≤_ at hh
      have he := mul_le_mul_of_nonneg_left hi (add_nonneg hM (abs_nonneg c))
      linarith only [hh,hw i.val x,he]
    exact ⟨hf (argmax f),hf (argmin f)⟩

end
end FiniteRange.Games
