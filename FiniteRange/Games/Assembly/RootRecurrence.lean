import FiniteRange.Games.Assembly.LineRootLaw

/-! L3. A positive-measure marked event is reached on the forward
progression of an ergodic stationary shift. Choose the rational roots
there at a single sequence of arbitrarily small discounts. -/
open Filter Topology MeasureTheory Set
namespace FiniteRange.Games
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem ergodic_positive_event_hit (T : Ω→Ω) (hT : Ergodic T μ) (hX6 : X6Pointwise μ)
    (S : Set Ω) (hS : NullMeasurableSet S μ) (hpos : 0<μ S) :
    ∀ᵐ ω ∂μ, ∃ n : ℕ, (T^[n]) ω∈S := by
  let f := S.indicator (fun _ : Ω => (1:ℝ))
  have hf : Integrable f μ := (integrable_const 1).indicator₀ hS
  have hF : (∫ ω, f ω ∂μ)=μ.real S := by
    rw [show f=S.indicator (fun _ : Ω => (1:ℝ)) from rfl,integral_indicator₀ hS,integral_const]
    simp [measureReal_def]
  have hreal : 0<μ.real S := ENNReal.toReal_pos (ne_of_gt hpos) (measure_ne_top _ _)
  filter_upwards [ergodic_average_ae hX6 T hT f hf] with ω hw
  by_contra! hn
  have he (n : ℕ) : ergodicAverage T f n ω=0 := by
    unfold ergodicAverage
    have hh : (∑ j∈Finset.range n, f ((T^[j]) ω))=0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [f,hn j]
    rw [hh,zero_div]
  simp_rw [he,hF] at hw
  exact hreal.ne' (tendsto_nhds_unique hw tendsto_const_nhds)

theorem rational_mark_recurrence (T : Ω→Ω) (hT : Ergodic T μ) (hX6 : X6Pointwise μ)
    (shift : ℤ→Ω→Ω) (m : ℤ) (hpow : ∀ n : ℕ, T^[n]=shift ((n:ℤ)*m))
    (F : ℚ→Ω→ℤ→ℝ) {a η ε : ℝ}
    (hmes : ∀ θ : ℚ, 0<θ → ∀ k, AEMeasurable (fun ω => F θ ω k) μ)
    (hstat : ∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ k x, F θ (shift k ω) x=F θ ω (x+k))
    (hpos : 0<μ {ω | ∀ N : ℕ, RationalLowMark F a η ε N ω 0}) :
    ∀ᵐ ω ∂μ, ∃ k : ℕ, ∀ N, RationalLowMark F a η ε N ω ((k:ℤ)*m) := by
  let S := {ω | ∀ N : ℕ, RationalLowMark F a η ε N ω 0}
  have hS : NullMeasurableSet S μ := by
    rw [show S=⋂ N : ℕ, {ω | RationalLowMark F a η ε N ω 0} by ext ω; simp [S]]
    exact NullMeasurableSet.iInter (fun N => rationalLowMark_nullMeasurable F hmes a η ε N 0)
  filter_upwards [ergodic_positive_event_hit T hT hX6 S hS hpos,hstat] with ω hhit hstat
  obtain ⟨k,hk⟩ := hhit
  rw [hpow] at hk
  refine ⟨k,fun N => ?_⟩
  obtain ⟨θ,hθ,hθ',hroot⟩ := hk N
  refine ⟨θ,hθ,hθ',?_⟩
  unfold LowRoot at hroot ⊢
  constructor
  · simpa only [hstat θ hθ ((k:ℤ)*m) 0,zero_add] using hroot.1
  · intro z hz
    have hh := hroot.2 (z-(k:ℤ)*m) (by omega)
    rw [hstat θ hθ ((k:ℤ)*m) (z-(k:ℤ)*m),
      hstat θ hθ ((k:ℤ)*m) 0,sub_add_cancel,zero_add] at hh
    have he : (0-(z-(k:ℤ)*m):ℤ)=(k:ℤ)*m-z := by ring
    rwa [he] at hh

omit [MeasurableSpace Ω] in
theorem rational_root_sequence (F : ℚ→Ω→ℤ→ℝ) (a η ε : ℝ) (ω : Ω) (k : ℤ)
    (hmark : ∀ N : ℕ, RationalLowMark F a η ε N ω k) {δ : ℝ} (hδ : 0<δ) :
    ∃ θ : ℕ→ℚ, (∀ j, 0<θ j ∧ (θ j:ℝ)<δ) ∧
      Tendsto (fun j => (θ j:ℝ)) atTop (𝓝 0) ∧
      ∀ j, (θ j:ℝ)*F (θ j) ω k<a-4*η ∧
        ∀ z≤k, -ε*((k-z:ℤ):ℝ)≤F (θ j) ω z-F (θ j) ω k := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  have hN' : 1/((N:ℝ)+1)<δ := by
    apply (div_lt_iff₀ (by positivity : 0<(N:ℝ)+1)).mpr
    have hh := (div_lt_iff₀ hδ).mp hN
    nlinarith only [hh,hδ]
  choose θ hθ hθ' hroot using fun j : ℕ => hmark (j+N)
  have hpos : ∀ j, 0<(θ j:ℝ) := fun j => by exact_mod_cast hθ j
  have hcut (j : ℕ) : (θ j:ℝ)<δ := by
    have hh : (N:ℝ)+1≤((j+N:ℕ):ℝ)+1 := by
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    exact ((hθ' j).trans_le (one_div_le_one_div_of_le (by positivity) hh)).trans hN'
  refine ⟨θ,fun j => ⟨hθ j,hcut j⟩,?_,?_⟩
  · have htop : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun j : ℕ => 1/((j:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop htop
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    · exact fun j => (hpos j).le
    · intro j
      exact (hθ' j).le.trans (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) N]))
  · intro j
    refine ⟨?_,(hroot j).2⟩
    have hh := (lt_div_iff₀ (hpos j)).mp (hroot j).1
    linarith only [hh]

end
end FiniteRange.Games
