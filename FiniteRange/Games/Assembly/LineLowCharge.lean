import FiniteRange.Games.Assembly.LineMarkCharge
import Mathlib.Data.Int.Interval

/-! L2: place the actual clipped running-minimum charge into a
centered interval whose radius is proportional to reciprocal rate. -/
open scoped BigOperators
namespace FiniteRange.Games
noncomputable section

theorem line_low_charge (F K : ℤ→ℝ) {M ε a η θ A C : ℝ}
    (_hM : 0≤M) (hε : 0<ε) (_hη : 0<η) (hθ : 0<θ) (hθ' : θ≤1)
    (hA : 0<A) (hC : 0≤C) (hscale : a-4*η≤ -M+ε*A)
    (hF : ∀ x, |θ*F x|≤M) {m r : ℤ} (hm : 0<m)
    (hr : |(r:ℝ)|≤C/θ) (hlow : θ*F r<a-5*η)
    (hK : ∀ x, 0≤K x) (hcost : ∀ x, F x-F (x+m)≤K x) :
    let R := ⌈(C+A+1)/θ⌉₊
    (C+A+1)/θ≤(R:ℝ) ∧ θ*((R:ℝ)+1)≤C+A+3 ∧
      η/θ≤∑ k∈Finset.Icc (-(R:ℤ)) (R:ℤ),
        rootWeight F K ε ((a-4*η)/θ) m k := by
  let n := ⌈A/θ⌉₊
  let k₀ := r-(n:ℤ)
  let R := ⌈(C+A+1)/θ⌉₊
  let level := (a-4*η)/θ
  have hn₁ : A/θ≤(n:ℝ) := Nat.le_ceil _
  have hn₂ : (n:ℝ)≤A/θ+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hnθ := (div_le_iff₀ hθ).mp hn₁
  have hR₁ : (C+A+1)/θ≤(R:ℝ) := Nat.le_ceil _
  have hR₂ : (R:ℝ)≤(C+A+1)/θ+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hRcost : θ*((R:ℝ)+1)≤C+A+3 := by
    have hh := mul_le_mul_of_nonneg_left hR₂ hθ.le
    have he : θ*((C+A+1)/θ+1)=C+A+1+θ := by field_simp [hθ.ne']
    rw [he] at hh
    linarith only [hh,hθ']
  have hF' : ∀ x, |F x|≤M/θ := by
    intro x
    have hh := hF x
    rw [abs_mul,abs_of_pos hθ] at hh
    exact (le_div_iff₀ hθ).mpr (by linarith only [hh])
  have hk₀ : k₀≤r := by dsimp [k₀]; omega
  have hstart : level≤runningMin F ε r k₀ := by
    apply runningMin_initial_above F hε hF' r k₀
    have he : ((r-k₀:ℤ):ℝ)=(n:ℝ) := by dsimp [k₀]; push_cast; ring
    rw [he]
    dsimp [level]
    apply (div_le_iff₀ hθ).mpr
    have hh := mul_le_mul_of_nonneg_left hnθ hε.le
    have he' : (-(M/θ)+ε*(n:ℝ))*θ= -M+ε*((n:ℝ)*θ) := by field_simp [hθ.ne']
    rw [he']
    linarith only [hscale,hh]
  have hcharge := line_mark_weight F K hε hF' hm hk₀ hK hcost hstart
  have hdiff : η/θ≤level-F r := by
    apply (div_le_iff₀ hθ).mpr
    dsimp [level]
    have he : ((a-4*η)/θ-F r)*θ=a-4*η-θ*F r := by field_simp [hθ.ne']
    rw [he]
    linarith only [hlow]
  let S := (Finset.range (r-k₀).toNat).image (fun i : ℕ => k₀+(i:ℤ)+1)
  have hS : S⊆Finset.Icc (-(R:ℤ)) (R:ℤ) := by
    intro k hk
    obtain ⟨i,hi,hik⟩ := Finset.mem_image.mp hk
    have hi' : i<(r-k₀).toNat := Finset.mem_range.mp hi
    have hk₁ : k₀≤k := by omega
    have hk₂ : k≤r := by
      have he : (((r-k₀).toNat:ℕ):ℤ)=r-k₀ := Int.toNat_of_nonneg (by omega)
      omega
    have hk₃ : |(k:ℝ)-(r:ℝ)|≤(n:ℝ) := by
      have hcast₁ : (k₀:ℝ)≤k := by exact_mod_cast hk₁
      have hcast₂ : (k:ℝ)≤r := by exact_mod_cast hk₂
      have he : (k₀:ℝ)=(r:ℝ)-n := by simp [k₀]
      rw [he] at hcast₁
      exact abs_le.mpr ⟨by linarith only [hcast₁],by linarith only [hcast₂,Nat.cast_nonneg (α:=ℝ) n]⟩
    have hkabs : |(k:ℝ)|≤(C+A+1)/θ := by
      have htri := abs_add_le (r:ℝ) ((k:ℝ)-(r:ℝ))
      rw [show (r:ℝ)+((k:ℝ)-(r:ℝ))=k by ring] at htri
      have hh : |(k:ℝ)|≤C/θ+A/θ+1 := by linarith only [htri,hr,hk₃,hn₂]
      apply hh.trans
      apply (le_div_iff₀ hθ).mpr
      have he : (C/θ+A/θ+1)*θ=C+A+θ := by field_simp [hθ.ne']
      rw [he]
      linarith only [hθ']
    have hh := abs_le.mp (hkabs.trans hR₁)
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
  have hsum : (∑ k∈S, rootWeight F K ε level m k)=
      ∑ i∈Finset.range (r-k₀).toNat, rootWeight F K ε level m (k₀+(i:ℤ)+1) := by
    unfold S
    apply Finset.sum_image
    intro i _ j _ h
    dsimp only at h
    omega
  have hnon : ∀ k, 0≤rootWeight F K ε level m k := by
    intro k
    unfold rootWeight
    split_ifs
    · exact add_nonneg (hK _) (mul_nonneg hε.le (by exact_mod_cast hm.le))
    · exact le_rfl
  have hsum' := Finset.sum_le_sum_of_subset_of_nonneg hS (fun k _ _ => hnon k)
  rw [hsum] at hsum'
  exact ⟨hR₁,hRcost,(hdiff.trans hcharge).trans hsum'⟩

end
end FiniteRange.Games
