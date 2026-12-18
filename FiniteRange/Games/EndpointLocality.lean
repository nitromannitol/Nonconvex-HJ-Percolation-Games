import FiniteRange.Games.CubeReconstruction
import FiniteRange.Games.SegmentMean

/-! O2: an actual feasible endpoint block is measurable with respect to
the union of all length-m path departure supports. The same support,
translated by the block's start, works at every repeated endpoint. -/

open MeasureTheory

namespace FiniteRange.Games

noncomputable section

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A] {d : ℕ}

def endpointSupport (q : A → Site d) (m : ℕ) : Finset (Site d) :=
  (actionWords (A := A) m).biUnion (fun w => (pathDepartures q 0 w).toFinset)

theorem endpointTotal_support_congr (q : A → Site d) (g h : Site d → A → ℝ)
    (m : ℕ) (z : Site d) (he : ∀ y∈endpointSupport q m, ∀ i, g y i=h y i) :
    endpointTotal q g m 0 z=endpointTotal q h m 0 z := by
  classical
  have hval : endpointValues q g m 0 z=endpointValues q h m 0 z := by
    unfold endpointValues
    congr 1
    apply Finset.image_congr
    intro w hw
    apply pathReward_departure_congr
    intro y hy i
    exact he y (Finset.mem_biUnion.mpr ⟨w,(Finset.mem_filter.mp hw).1,List.mem_toFinset.mpr hy⟩) i
  apply le_antisymm
  · apply Finset.le_max'
    rw [← hval]
    exact Finset.max'_mem _ _
  · apply Finset.le_max'
    rw [hval]
    exact Finset.max'_mem _ _

omit [MeasurableSpace Ω] in
theorem endpoint_shift_measurable_restriction (q : A → Site d) (m : ℕ) (z x : Site d)
    (g : Ω → Site d → A → ℝ) :
    Measurable[restrictionSigma (fun ω y i (_ : Unit) => g ω y i)
      ((fun y => y+x) '' (endpointSupport q m : Set (Site d)))]
      (fun ω => endpointTotal q (shiftField x (g ω)) m 0 z) := by
  classical
  let S : Set (Site d) := (fun y => y+x) '' (endpointSupport q m : Set (Site d))
  let ms := restrictionSigma (fun ω y i (_ : Unit) => g ω y i) S
  let f : Ω → Site d → A → ℝ := fun ω y i => if y∈endpointSupport q m then g ω (y+x) i else 0
  have hf : Measurable[ms] f := by
    apply (@measurable_pi_iff _ _ _ ms _ _).mpr
    intro y
    apply (@measurable_pi_iff _ _ _ ms _ _).mpr
    intro a
    by_cases hy : y∈endpointSupport q m
    · have hsite : Measurable[ms] (fun ω => fun i (_ : Unit) => g ω (y+x) i) :=
        measurable_iff_comap_le.mpr
          (le_iSup (fun y' : S => MeasurableSpace.comap (fun ω => fun i (_ : Unit) => g ω y' i) inferInstance)
            ⟨y+x,⟨y,hy,rfl⟩⟩)
      simpa [f,hy,Function.comp_def] using ((measurable_pi_apply ()).comp ((measurable_pi_apply a).comp hsite))
    · simp [f,hy]
  have h := @endpointTotal_measurable (Site d) A Ω _ _ _ ms q f hf m 0 z
  have he : (fun ω => endpointTotal q (shiftField x (g ω)) m 0 z)=(fun ω => endpointTotal q (f ω) m 0 z) := by
    funext ω
    apply endpointTotal_support_congr
    intro y hy a
    simp [shiftField,f,hy]
  rw [he]
  exact h

set_option maxHeartbeats 600000 in
/-- Concatenation of actual repeated feasible endpoint blocks gives
a valid lower bound on the unrestricted horizon value. -/
theorem endpoint_block_total_lower (q : A → Site d) (g : Site d → A → ℝ)
    (hg : ∀ y i, 0≤g y i) (m : ℕ) (z x : Site d)
    (hfeas : ∃ w : List A, w.length=m ∧ pathDisplacement q w=z)
    (rule : Rule) (j n : ℕ) (hjn : j*m≤n) :
    (∑ k∈Finset.range j, endpointTotal q (shiftField (x+k • z) g) m 0 z)≤
      (singlePlayerGame q g).total rule n x := by
  obtain ⟨w,hw,hz⟩ := hfeas
  have hfeas' (j : ℕ) : ∃ v : List A, v.length=j*m ∧ pathDisplacement q v=j • z := by
    induction j with
    | zero => exact ⟨[],by simp,by simp [pathDisplacement]⟩
    | succ j ih =>
      obtain ⟨v,hv,hd⟩ := ih
      refine ⟨v++w,by simp [hv,hw,Nat.succ_mul],?_⟩
      rw [pathDisplacement_append,hd,hz,succ_nsmul]
  have hblock (j : ℕ) :
      (∑ k∈Finset.range j, endpointTotal q (shiftField (x+k • z) g) m 0 z)≤
        endpointTotal q g (j*m) x (x+j • z) := by
    induction j with
    | zero => simp [endpointTotal_nonneg]
    | succ j ih =>
      obtain ⟨v,hv,hd⟩ := hfeas' j
      have hs := endpointTotal_superadd q g hg (j*m) m x (x+j • z) (x+(j+1) • z)
        ⟨v,hv,by rw [hd]⟩ ⟨w,hw,by rw [hz,succ_nsmul,add_assoc]⟩
      have ht := endpointTotal_translate q g hg m (x+j • z) 0 z ⟨w,hw,by simp [hz]⟩
      rw [zero_add,show z+(x+j • z)=x+(j+1) • z by rw [succ_nsmul]; abel] at ht
      change endpointTotal q (shiftField (x+j • z) g) m 0 z=_ at ht
      rw [Finset.sum_range_succ,Nat.succ_mul,ht]
      exact (add_le_add_left ih _).trans hs
  obtain ⟨v,hv,hd⟩ := hfeas' j
  obtain ⟨v,hv,_,he⟩ := endpointTotal_attained q g hg (j*m) x (x+j • z) ⟨v,hv,by rw [hd]⟩
  have htotal := singlePlayer_total_ge_path q g rule x v
  rw [he,hv] at htotal
  exact (hblock j).trans (htotal.trans ((singlePlayerGame q g).evaluation_mono_age rule
    zero_le_one zero_le_one (fun x i _ => hg x i) x hjn))

end
end FiniteRange.Games
