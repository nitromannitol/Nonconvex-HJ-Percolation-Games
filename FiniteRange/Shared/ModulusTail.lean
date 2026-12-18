import FiniteRange.Shared.ModulusTransfer

/-! G10. Transfer at one tolerance at a time, simultaneously for all
positive ages. The later-time estimates also identify both thresholds. -/
open Set MeasureTheory Filter Topology
namespace FiniteRange.HJ
open FiniteRange.Shared
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → Evolution d} {F : ℕ → Ω → Evolution d}
    {U : Space d → ℝ} {V : ℕ → Space d → ℝ} {P J ν η : ℝ} {l : ℕ}

def LaterBound (μ : Measure Ω) (S : Ω → Evolution d) (U : Space d → ℝ) :=
  ∀ n : ℕ, n ≠ 0 → ∀ P J ν η : ℝ, 0 ≤ J → 0 ≤ ν → 0 < η →
    LogTail n (fun t => μ.real {ω | ∃ u ≥ t, ∃ x p : Space d, ‖x‖ ≤ J*u^ν ∧ ‖p‖ ≤ P ∧
      η < |affineDecrease (S ω) u x p - U p|})

theorem transfer_later (h : ClosePlanes S F) (hf : ∀ j, AffineConclusion μ (F j) (V j))
    (hl : ∀ P ≥ (0:ℝ), TendstoUniformlyOn V U atTop {p | ‖p‖ ≤ P}) :
    LaterBound μ S U := by
  intro n hn P J ν η hJ hν hη A hA
  obtain ⟨e,_,he,hb⟩ := h (max 0 P) (le_max_left _ _)
  have hh := Metric.tendstoUniformlyOn_iff.mp (hl (max 0 P) (le_max_left _ _))
    (η/4) (by positivity)
  obtain ⟨j,hj,hj'⟩ := (hh.and (he.eventually (gt_mem_nhds (by positivity : 0 < η/4)))).exists
  obtain ⟨s,hs⟩ := (hf j).later n hn P J ν (η/2) A hJ hν (by positivity) hA
  filter_upwards [eventually_ge_atTop s,eventually_gt_atTop 0] with t ht ht'
  apply le_trans _ (hs t ht)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨u,hu,x,p,hx,hp,hbad⟩
  refine ⟨u,hu,x,p,hx,hp,?_⟩
  have hp' := hp.trans (le_max_right 0 P)
  have hu' := hj p hp'
  rw [Real.dist_eq] at hu'
  have hd := hb j ω u (ht'.trans_le hu) x p hp'
  by_contra! hsmall
  rcases lt_abs.mp hbad with hbad | hbad <;>
    linarith [(abs_le.mp hd).1,(abs_le.mp hd).2,(abs_lt.mp hu').1,(abs_lt.mp hu').2,
      (abs_le.mp hsmall).1,(abs_le.mp hsmall).2]

theorem LaterBound.fixed (h : LaterBound μ S U) (hl : l ≠ 0)
    (hJ : 0 ≤ J) (hη : 0 < η) :
    LogTail l (fun t => μ.real {ω | ∃ x p : Space d, ‖x‖ ≤ J*t ∧ ‖p‖ ≤ P ∧
      η < |affineDecrease (S ω) t x p - U p|}) := by
  refine LogTail.mono (h l hl P J 1 η hJ zero_le_one hη) (Eventually.of_forall fun t => ?_)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨x,p,hx,hp,hb⟩
  exact ⟨t,le_rfl,x,p,by rwa [Real.rpow_one],hp,hb⟩

theorem LaterBound.levels (h : LaterBound μ S U) (hl : l ≠ 0) :
    levelU μ hl (affineField S) = U ∧ levelV μ hl (affineField S) = U := by
  let R := strong (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id) hl
  suffices hs : ∀ p, upper (R.good μ) (origin (affineField S) p) = U p ∧
      lower (R.good μ) (origin (affineField S) p) = U p from
    ⟨funext fun p => (hs p).1,funext fun p => (hs p).2⟩
  intro p
  let X := origin (affineField S) p
  have hb (ε : ℝ) (he : 0 < ε) : ∀ᶠ z in R.good μ, |X z-U p| ≤ ε := by
    apply (R.eventually_iff μ (P := fun t ω => |X (t,ω)-U p| ≤ ε)).mpr
    refine R.mono (g := fun t => μ.real {ω | ∃ x q : Space d, ‖x‖ ≤ 0*t ∧ ‖q‖ ≤ ‖p‖ ∧
      ε < |affineDecrease (S ω) t x q - U q|}) ?_ (h.fixed hl le_rfl he)
    filter_upwards with t
    exact measureReal_mono (fun ω hω => ⟨0,p,by simp,le_rfl,lt_of_not_ge hω⟩) (measure_ne_top _ _)
  have ht : TailBound (R.good μ) X :=
    ⟨⟨U p-1,(hb 1 one_pos).mono fun _ hz => by linarith [(abs_le.mp hz).1]⟩,
      ⟨U p+1,(hb 1 one_pos).mono fun _ hz => by linarith [(abs_le.mp hz).2]⟩⟩
  have h₁ : upper (R.good μ) X ≤ U p := by
    by_contra! hh
    obtain ⟨a,ha,ha'⟩ := exists_between hh
    exact ha'.not_ge (ht.upper_le ((hb (a-U p) (by linarith)).mono fun _ hz => by
      linarith [(abs_le.mp hz).2]))
  have h₂ : U p ≤ lower (R.good μ) X := by
    by_contra! hh
    obtain ⟨a,ha,ha'⟩ := exists_between hh
    exact ha.not_ge (ht.le_lower ((hb (U p-a) (by linarith)).mono fun _ hz => by
      linarith [(abs_le.mp hz).1]))
  have h₃ := lower_le_upper ht ht (Eventually.of_forall fun _ => le_rfl)
  exact ⟨le_antisymm h₁ (h₂.trans h₃),le_antisymm (h₃.trans h₁) h₂⟩

end FiniteRange.HJ
