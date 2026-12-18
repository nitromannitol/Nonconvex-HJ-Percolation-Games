import FiniteRange.Games.Assembly.LinePeakTruncation

/-! L9. The finite-range estimate for truncated peaks, with a union over
the tested integer sites and lengths. Nonnegativity controls all short
intervals by a single longer tested interval. -/
open ProbabilityTheory Filter MeasureTheory Set
open scoped BigOperators
namespace FiniteRange.Games
noncomputable section

theorem leftIntervalSum_mono_length (F : ℤ→ℝ) (hF : ∀ x, 0≤F x)
    {n m : ℕ} (hnm : n≤m) (z : ℤ) :
    leftIntervalSum F n z≤leftIntervalSum F m z := by
  change lineExcessSum false F n z≤lineExcessSum false F m z
  simp_rw [lineExcessSum_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm) fun i _ _ => hF _

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem line_peak_sum_probability (g : Ω→PayoffField ℤ I J) (hg : Measurable g)
    {ρ r : ℝ} (hρ : 0≤ρ) (hr : 0≤r)
    (hdep : ∀ S T : Set ℤ, SeparatedBy (fun x y : ℤ => |((x-y:ℤ):ℝ)|) ρ S T →
      Indep (restrictionSigma g S) (restrictionSigma g T) μ)
    (F : Ω→ℤ→ℝ) (hF : ∀ x, Measurable[restrictionSigma g (lineNeighborhood r x)] (fun ω => F ω x))
    {B C c : ℝ} (hB : 0<B) (hC : 0<C) (hc : 0<c)
    (hbound : ∀ᵐ ω ∂μ, ∀ x, |F ω x|≤B) (right : Bool)
    (htail : ∀ z : ℤ, ∀ n : ℕ, μ.real {ω | 0<lineExcessSum right (F ω) n z}≤C*Real.exp (-c*n)) :
    ∃ K₀ : ℝ, 0<K₀ ∧ ∀ z : ℤ, ∀ (s L N K : ℕ), 1≤s → s≤N → 0<L → 0<K →
      ρ+1+2*(r+(L:ℝ))≤(K:ℝ) →
      μ.real {ω | ∃ n≤N, K₀*((n:ℝ)+s)<
        leftIntervalSum (lineExcessPeak right (F ω)) n z}≤
      (N:ℝ)*(C/(1-Real.exp (-c))*Real.exp (-c*L))+
        ((N:ℝ)+1)*(2*(K:ℝ))*Real.exp (-(s:ℝ)/(2*(K:ℝ)^2*(B*L)^2)) := by
  have hm (x : ℤ) : Measurable (fun ω => F ω x) :=
    (hF x).mono (restrictionSigma_le g hg _) le_rfl
  obtain ⟨K₀,hK₀,hmean⟩ := truncatedLinePeak_mean F hm hB hC hc hbound right htail
  refine ⟨K₀+1,by linarith only [hK₀],?_⟩
  intro z s L N K hs hsN hL hK hsep
  let Y := fun ω => lineExcessPeak right (F ω)
  let Z := fun ω => truncatedLinePeak right (F ω) L
  let E := fun i : Fin N => {ω | Y ω (z-(i.val:ℤ))≠Z ω (z-(i.val:ℤ))}
  let G := fun n : Fin (N+1) => {ω | s≤n.val ∧
    (K₀+1)*(n.val:ℝ)<leftIntervalSum (Z ω) n.val z}
  have hYn : ∀ ω x, 0≤Z ω x := fun ω x => truncatedLinePeak_nonneg right (F ω) L x
  have hE (i : Fin N) :
      μ.real (E i)≤C/(1-Real.exp (-c))*Real.exp (-c*L) :=
    lineExcessPeak_truncation_tail F hC hc right htail L (z-(i.val:ℤ))
  have hG (n : Fin (N+1)) : μ.real (G n)≤
      2*(K:ℝ)*Real.exp (-(s:ℝ)/(2*(K:ℝ)^2*(B*L)^2)) := by
    have hZ : ∀ x, Measurable[restrictionSigma g (lineNeighborhood (r+L) x)] (fun ω => Z ω x) :=
      fun x => truncatedLinePeak_local g F hF right L x
    have hZbound : ∀ᵐ ω ∂μ, ∀ x, |Z ω x|≤B*L := by
      filter_upwards [hbound] with ω hw x
      obtain ⟨hl,hu⟩ := truncatedLinePeak_bound right (F ω) hB.le hw L x
      rwa [abs_of_nonneg hl]
    by_cases hn : s≤n.val
    · have hh := line_local_sum_tail g hg hρ (show 0≤r+(L:ℝ) by positivity)
        hdep Z hZ (show 0<B*(L:ℝ) by positivity) hZbound hK hsep one_pos false z n.val
      apply le_trans _ (hh.trans _)
      · apply measureReal_mono _ (measure_ne_top _ _)
        intro ω hw
        change _ ∧ _ at hw
        have hsum := hw.2
        change (K₀+1)*(n.val:ℝ)<lineExcessSum false (Z ω) n.val z at hsum
        rw [lineExcessSum_eq_sum] at hsum
        have hsum' : (∑ i∈Finset.range n.val, ∫ ω', Z ω' (intervalPoint false z i) ∂μ)≤K₀*n.val := by
          calc
            _ ≤ ∑ _i∈Finset.range n.val, K₀ := Finset.sum_le_sum fun i _ => hmean L _
            _ = _ := by simp; ring
        change 1*(n.val:ℝ)< |∑ i∈Finset.range n.val,
          (Z ω (intervalPoint false z i)-∫ ω',Z ω' (intervalPoint false z i) ∂μ)|
        rw [Finset.sum_sub_distrib]
        linarith only [hsum,hsum',le_abs_self ((∑ i∈Finset.range n.val,Z ω (intervalPoint false z i))-
          ∑ i∈Finset.range n.val,∫ ω',Z ω' (intervalPoint false z i) ∂μ)]
      · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
        have hn' : (s:ℝ)≤n.val := by exact_mod_cast hn
        have hd : 0<2*(K:ℝ)^2*(B*(L:ℝ))^2 := by positivity
        rw [one_pow]
        rw [show -(1/(2*(K:ℝ)^2*(B*(L:ℝ))^2))*(n.val:ℝ)=
          -(n.val:ℝ)/(2*(K:ℝ)^2*(B*L)^2) by ring]
        exact div_le_div_of_nonneg_right (neg_le_neg hn') hd.le
    · have he : G n=∅ := by ext ω; simp [G,hn]
      rw [he,measureReal_empty]
      positivity
  have hsubset :
      {ω | ∃ n≤N, (K₀+1)*((n:ℝ)+s)<leftIntervalSum (Y ω) n z}⊆
        (⋃ i,E i)∪(⋃ n,G n) := by
    rintro ω ⟨n,hn,hbad⟩
    by_contra! hno
    have hsites : ∀ i<N, Y ω (z-(i:ℤ))=Z ω (z-(i:ℤ)) := by
      intro i hi
      by_contra hne
      exact hno (Or.inl (mem_iUnion.mpr ⟨(⟨i,hi⟩:Fin N),hne⟩))
    have hident : leftIntervalSum (Y ω) n z=leftIntervalSum (Z ω) n z := by
      change lineExcessSum false (Y ω) n z=lineExcessSum false (Z ω) n z
      simp_rw [lineExcessSum_eq_sum]
      apply Finset.sum_congr rfl
      intro i hi
      exact hsites i ((Finset.mem_range.mp hi).trans_le hn)
    let n' := max n s
    have hn' : n'≤N := max_le hn hsN
    have htest : leftIntervalSum (Z ω) n' z≤(K₀+1)*(n':ℝ) := by
      by_contra! ht
      exact hno (Or.inr (mem_iUnion.mpr ⟨(⟨n',by omega⟩:Fin (N+1)),le_max_right _ _,ht⟩))
    have hmono := leftIntervalSum_mono_length (Z ω) (hYn ω) (le_max_left n s) z
    have hlen : (n':ℝ)≤(n:ℝ)+s := by exact_mod_cast (show n'≤n+s by dsimp [n']; omega)
    rw [hident] at hbad
    linarith only [hbad,hmono,htest,mul_le_mul_of_nonneg_left hlen (show 0≤K₀+1 by linarith only [hK₀])]
  calc
    _ ≤ μ.real ((⋃ i,E i)∪(⋃ n,G n)) := measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ μ.real (⋃ i,E i)+μ.real (⋃ n,G n) := measureReal_union_le _ _
    _ ≤ (∑ i, μ.real (E i))+(∑ n, μ.real (G n)) :=
      add_le_add (measureReal_iUnion_fintype_le E) (measureReal_iUnion_fintype_le G)
    _ ≤ (∑ _i : Fin N,C/(1-Real.exp (-c))*Real.exp (-c*L))+
        (∑ _n : Fin (N+1),2*(K:ℝ)*Real.exp (-(s:ℝ)/(2*(K:ℝ)^2*(B*L)^2))) :=
      add_le_add (Finset.sum_le_sum fun i _ => hE i) (Finset.sum_le_sum fun n _ => hG n)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]; ring

end
end FiniteRange.Games
