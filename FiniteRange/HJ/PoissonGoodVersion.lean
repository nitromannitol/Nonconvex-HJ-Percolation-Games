import FiniteRange.HJ.MarkedPoisson

noncomputable section

namespace FiniteRange.HJ

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {intensity : ℕ → ℝ}

def markedTypeSlice (i : CountIndex d) : MarkedCountIndex d :=
  ⟨{i.1} ×ˢ (i.2 : Set (Space d)),(measurableSet_singleton i.1).prod i.2.property⟩

def markedTranslate (a : Space d) (A : MarkedCountIndex d) : MarkedCountIndex d :=
  ⟨(fun z : MarkSpace d => (z.1,z.2-a)) ⁻¹' (A : Set (MarkSpace d)),
    (measurable_fst.prodMk (measurable_snd.sub measurable_const)) A.property⟩

def countTranslate (a : Space d) (i : CountIndex d) : CountIndex d :=
  ⟨i.1,⟨(fun x : Space d => x-a) ⁻¹' (i.2 : Set (Space d)),
    (measurable_id.sub measurable_const) i.2.property⟩⟩

theorem markedTypeSlice_translate (a : Space d) (i : CountIndex d) :
    markedTypeSlice (countTranslate a i) = markedTranslate a (markedTypeSlice i) := by
  apply Subtype.ext
  rfl

omit [IsProbabilityMeasure μ] in
/-- Stationarity of the full marked count law, from its count-distribution
uniqueness proof, restricted to the single-type count indices. -/
theorem RawMarkedPoisson.type_stationary (N : RawMarkedPoisson (d := d) μ intensity)
    (hstat : ∀ a : Space d,
      Measure.map (fun ω (A : MarkedCountIndex d) => N.count ω (markedTranslate a A)) μ =
      Measure.map (fun ω (A : MarkedCountIndex d) => N.count ω A) μ) :
    ∀ a : Space d,
      Measure.map (fun ω (i : CountIndex d) => N.typeCount ω i.1 (countTranslate a i).2) μ =
      Measure.map (fun ω (i : CountIndex d) => N.typeCount ω i.1 i.2) μ := by
  intro a
  let T : (MarkedCountIndex d → ℝ≥0∞) → CountIndex d → ℝ≥0∞ :=
    fun f i => f (markedTypeSlice i)
  have hT : Measurable T := measurable_pi_lambda _ fun i => measurable_pi_apply (markedTypeSlice i)
  have hN : Measurable (fun ω (A : MarkedCountIndex d) => N.count ω A) :=
    measurable_pi_lambda _ fun A => N.count_measurable A A.property
  have hNt : Measurable (fun ω (A : MarkedCountIndex d) => N.count ω (markedTranslate a A)) :=
    measurable_pi_lambda _ fun A => N.count_measurable _ (markedTranslate a A).property
  have h := congrArg (Measure.map T) (hstat a)
  rw [Measure.map_map hT hNt,Measure.map_map hT hN] at h
  have he : (T ∘ fun ω (A : MarkedCountIndex d) => N.count ω (markedTranslate a A)) =
      fun ω (i : CountIndex d) => N.typeCount ω i.1 (countTranslate a i).2 := by
    funext ω i
    rw [N.typeCount_apply _ _ (countTranslate a i).2.property]
    rfl
  have he' : (T ∘ fun ω (A : MarkedCountIndex d) => N.count ω A) =
      fun ω (i : CountIndex d) => N.typeCount ω i.1 i.2 := by
    funext ω i
    rw [N.typeCount_apply _ _ i.2.property]
    rfl
  rw [he,he'] at h
  exact h

omit [MeasurableSpace Ω] in
theorem poissonSigma_eq_comap (N : Ω → CountIndex d → ℝ≥0∞) (E : Set (Space d)) :
    poissonSigma N E = MeasurableSpace.comap (fun ω (i : {i : CountIndex d //
      (i.2 : Set (Space d)) ⊆ E}) => N ω i.val) inferInstance := by
  let I := {i : CountIndex d // (i.2 : Set (Space d)) ⊆ E}
  let F : Ω → I → ℝ≥0∞ := fun ω i => N ω i.val
  apply le_antisymm
  · apply iSup_le
    intro i
    rw [← measurable_iff_comap_le]
    exact (measurable_pi_apply i).comp
      (show @Measurable Ω (I → ℝ≥0∞) (MeasurableSpace.comap F inferInstance) inferInstance F
        from measurable_iff_comap_le.mpr le_rfl)
  · change MeasurableSpace.comap F inferInstance ≤ poissonSigma N E
    rw [← measurable_iff_comap_le]
    letI : MeasurableSpace Ω := poissonSigma N E
    apply measurable_pi_lambda
    intro i
    rw [measurable_iff_comap_le]
    exact le_iSup (fun i : I => MeasurableSpace.comap (fun ω => N ω i.val) inferInstance) i

omit [IsProbabilityMeasure μ] in
theorem RawMarkedPoisson.type_restriction_le (N : RawMarkedPoisson (d := d) μ intensity)
    (E : Set (Space d)) :
    poissonSigma (fun ω i => N.typeCount ω i.1 i.2) E ≤
      markedPoissonSigma N.count (Set.univ ×ˢ E) := by
  apply iSup_le
  intro i
  have he : (fun ω => N.typeCount ω i.val.1 i.val.2) =
      fun ω => N.count ω (markedTypeSlice i.val) := by
    funext ω
    exact N.typeCount_apply ω i.val.1 i.val.2.property
  rw [he]
  exact le_iSup (fun j : {j : MarkedCountIndex d // (j : Set (MarkSpace d)) ⊆ Set.univ ×ˢ E} =>
    MeasurableSpace.comap (fun ω => N.count ω j.val) inferInstance)
    ⟨markedTypeSlice i.val,fun x hx => ⟨Set.mem_univ _,i.property hx.2⟩⟩

omit [IsProbabilityMeasure μ] in
theorem RawMarkedPoisson.type_independent (N : RawMarkedPoisson (d := d) μ intensity)
    {E F : Set (Space d)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hdis : Disjoint E F) :
    Indep (poissonSigma (fun ω i => N.typeCount ω i.1 i.2) E)
      (poissonSigma (fun ω i => N.typeCount ω i.1 i.2) F) μ := by
  have hd : Disjoint ((Set.univ : Set ℕ) ×ˢ E) (Set.univ ×ˢ F) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp hdis hx.2 hy.2
  have hi := N.independent _ _ (MeasurableSet.univ.prod hE) (MeasurableSet.univ.prod hF) hd
  rw [Indep_iff] at hi ⊢
  intro A B hA hB
  exact hi A B (N.type_restriction_le E _ hA) (N.type_restriction_le F _ hB)

/-- Modification on a measurable null set makes local finiteness true
for every environment. All joint count laws and independent restrictions
are unchanged, since the whole original configuration agrees almost surely. -/
theorem RawMarkedPoisson.goodVersion (N : RawMarkedPoisson (d := d) μ intensity)
    (hIntensity : ∀ m, 0 ≤ intensity m) (hs : Summable intensity)
    (hstat : ∀ a : Space d,
      Measure.map (fun ω (A : MarkedCountIndex d) => N.count ω (markedTranslate a A)) μ =
      Measure.map (fun ω (A : MarkedCountIndex d) => N.count ω A) μ) :
    ∃ Q : TrapPoissonLaw (d := d) μ intensity, N.points =ᵐ[μ] Q.points := by
  classical
  have hgood := N.locallyBounded_ae hIntensity hs
  obtain ⟨ω₀,h₀⟩ := hgood.exists
  obtain ⟨A,hA,hAm,hAn⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  let f := fun ω => if ω ∈ A then ω₀ else ω
  have hf : Measurable f := measurable_const.ite hAm measurable_id
  have hfe : f =ᵐ[μ] id := by
    filter_upwards [show ∀ᵐ ω ∂μ, ω ∉ A by simpa [ae_iff] using hAn] with ω hw
    simp [f,hw]
  have he : N.points =ᵐ[μ] (fun ω => N.points (f ω)) :=
    hfe.symm.mono fun ω hw => congrArg N.points hw
  let Qcount := fun ω m => N.typeCount (f ω) m
  refine ⟨⟨fun ω => N.points (f ω),Qcount,?_,?_,?_,?_,?_,?_⟩,he⟩
  · intro m B hB
    have hm : Measurable (fun ω => N.typeCount ω m B) := by
      simp_rw [N.typeCount_apply _ m hB]
      exact N.count_measurable _ ((measurableSet_singleton m).prod hB)
    exact hm.comp hf
  · exact fun ω m B hB => N.hit_type (f ω) m hB
  · intro ω
    unfold f
    split_ifs with h
    · exact h₀
    · exact not_not.mp (mt (@hA ω) h)
  · intro m hm B hB hfin n
    have he' : {ω | Qcount ω m B=n} =ᵐ[μ] {ω | N.typeCount ω m B=n} :=
      hfe.mono fun ω hw => by
        apply propext
        change Qcount ω m B = n ↔ N.typeCount ω m B = n
        have hw' : f ω=ω := hw
        simp [Qcount,hw']
    rw [measure_congr he']
    exact N.type_poisson m (hIntensity m) hB hfin n
  · intro E F hE hF hd
    have hind := N.type_independent hE hF hd
    rw [poissonSigma_eq_comap,poissonSigma_eq_comap] at hind ⊢
    have hi : IndepFun
        (fun ω (i : {i : CountIndex d // (i.2 : Set (Space d)) ⊆ E}) => N.typeCount ω i.val.1 i.val.2)
        (fun ω (i : {i : CountIndex d // (i.2 : Set (Space d)) ⊆ F}) => N.typeCount ω i.val.1 i.val.2) μ :=
      hind
    have he' (E : Set (Space d)) :
        (fun ω (i : {i : CountIndex d // (i.2 : Set (Space d)) ⊆ E}) => N.typeCount ω i.val.1 i.val.2)
          =ᵐ[μ] fun ω i => Qcount ω i.val.1 i.val.2 :=
      hfe.symm.mono fun ω hw => by
        funext i
        change ω=f ω at hw
        simp [Qcount,← hw]
    exact hi.congr (he' E) (he' F)
  · intro a
    have h := N.type_stationary hstat a
    have he₁ : (fun ω (i : CountIndex d) => Qcount ω i.1
        ((fun x : Space d => x-a) ⁻¹' (i.2 : Set (Space d)))) =ᵐ[μ]
        (fun ω (i : CountIndex d) => N.typeCount ω i.1 (countTranslate a i).2) :=
      hfe.mono fun ω hw => by
        funext i
        change f ω=ω at hw
        simp [Qcount,countTranslate,hw]
    have he₂ : (fun ω (i : CountIndex d) => Qcount ω i.1 i.2) =ᵐ[μ]
        (fun ω (i : CountIndex d) => N.typeCount ω i.1 i.2) :=
      hfe.mono fun ω hw => by
        funext i
        change f ω=ω at hw
        simp [Qcount,hw]
    rw [Measure.map_congr he₁,Measure.map_congr he₂,h]

end FiniteRange.HJ
