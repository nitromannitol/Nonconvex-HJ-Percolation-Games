import FiniteRange.Games.CenteredMarks

/-! L2. The weighted version of the two-sided ergodic mark estimate,
on an arbitrary probability space carrying an invertible integer shift.
The integrable dominating weight need not be bounded. -/
open Filter Topology MeasureTheory
open scoped BigOperators
namespace FiniteRange.Games
noncomputable section

theorem centered_weight_le_sums (f : ℤ→ℝ) (hf : ∀ z, 0≤f z) (R : ℕ) :
    (∑ k∈Finset.Icc (-(R:ℤ)) (R:ℤ), f k)≤
      (∑ j∈Finset.range (R+1), f (j:ℤ))+
        (∑ j∈Finset.range (R+1), f (-(j:ℤ))) := by
  classical
  let P := (Finset.range (R+1)).image (fun j : ℕ => (j:ℤ))
  let N := (Finset.range (R+1)).image (fun j : ℕ => -(j:ℤ))
  have hsub : Finset.Icc (-(R:ℤ)) (R:ℤ)⊆P∪N := by
    intro k hk
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hk
    by_cases h0 : 0≤k
    · have hk' : (k.toNat:ℤ)=k := Int.toNat_of_nonneg h0
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨k.toNat,Finset.mem_range.mpr (by omega),hk'⟩))
    · have hk' : ((-k).toNat:ℤ)= -k := Int.toNat_of_nonneg (by omega)
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨(-k).toNat,Finset.mem_range.mpr (by omega),by rw [hk',neg_neg]⟩))
  have h₁ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hf k)
  have h₂ : (∑ k∈P∪N, f k)≤(∑ k∈P, f k)+(∑ k∈N, f k) := by
    have hh := Finset.sum_union_inter (s₁:=P) (s₂:=N) (f:=f)
    have hn : 0≤∑ k∈P∩N, f k := Finset.sum_nonneg fun k _ => hf k
    linarith only [hh,hn]
  have hP : (∑ k∈P, f k)=∑ j∈Finset.range (R+1), f (j:ℤ) := by
    unfold P
    apply Finset.sum_image
    intro x _ y _ he
    change (x:ℤ)=(y:ℤ) at he
    exact_mod_cast he
  have hN : (∑ k∈N, f k)=∑ j∈Finset.range (R+1), f (-(j:ℤ)) := by
    unfold N
    apply Finset.sum_image
    intro x _ y _ he
    exact_mod_cast (neg_injective he)
  exact h₁.trans (by rwa [hP,hN] at h₂)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem weighted_centered_sparse (T : Ω≃ᵐΩ) (hT : MeasurePreserving T μ μ)
    (shift : ℤ→Ω→Ω) (hpos : ∀ n : ℕ, shift (n:ℤ)=T^[n])
    (hneg : ∀ n : ℕ, shift (-(n:ℤ))=T.symm^[n]) (hX6 : X6Pointwise μ)
    (f : ℕ→Ω→ℝ) (W : Ω→ℝ) (hW : Integrable W μ)
    (hfi : ∀ N, Integrable (f N) μ)
    (hnon : ∀ ω N, 0≤f N ω)
    (hbound : ∀ᵐ ω ∂μ, ∀ N, f N ω≤W ω)
    (hanti : ∀ᵐ ω ∂μ, Antitone (fun N => f N ω))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun N => f N ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ∀ ε>0, ∃ N : ℕ, ∀ᶠ R : ℕ in atTop,
      (∑ k∈Finset.Icc (-(R:ℤ)) (R:ℤ), f N (shift k ω))≤ε*((R:ℝ)+1) := by
  have hcond := conditional_marks_vanish (MeasurableSpace.invariants (T:Ω→Ω))
    (MeasurableSpace.invariants_le _) f W hW hfi (Eventually.of_forall hnon) hbound hanti hlim
  have hp := ae_all_iff.mpr (fun N => hX6 T hT (f N) (hfi N))
  have hn := ae_all_iff.mpr (fun N => hX6 T.symm (hT.symm T) (f N) (hfi N))
  have hinv : MeasurableSpace.invariants (T.symm:Ω→Ω) = MeasurableSpace.invariants (T:Ω→Ω) := invariants_inverse T.toEquiv
  rw [hinv] at hn
  filter_upwards [hcond,hp,hn] with ω hc hp hn ε he
  obtain ⟨N,hN⟩ := ((tendsto_order.mp hc).2 (ε/4) (by positivity)).exists
  refine ⟨N,?_⟩
  have hp' := (tendsto_order.mp (hp N)).2 (ε/2) (by linarith only [hN,he])
  have hn' := (tendsto_order.mp (hn N)).2 (ε/2) (by linarith only [hN,he])
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp (hp'.and hn')
  filter_upwards [eventually_ge_atTop r₀] with R hR
  obtain ⟨hP,hN'⟩ := hr₀ (R+1) (by omega)
  have hRpos : 0<((R+1:ℕ):ℝ) := by positivity
  change (∑ j∈Finset.range (R+1), f N (T^[j] ω))/((R+1:ℕ):ℝ)<ε/2 at hP
  change (∑ j∈Finset.range (R+1), f N (T.symm^[j] ω))/((R+1:ℕ):ℝ)<ε/2 at hN'
  have h₁ := (div_lt_iff₀ hRpos).mp hP
  have h₂ := (div_lt_iff₀ hRpos).mp hN'
  have hh := centered_weight_le_sums (fun k => f N (shift k ω)) (fun k => hnon _ _) R
  simp_rw [hpos,hneg] at hh
  rw [Nat.cast_succ] at h₁ h₂
  linarith only [hh,h₁,h₂]

end
end FiniteRange.Games
