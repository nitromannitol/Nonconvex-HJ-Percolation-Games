import FiniteRange.Games.CycleErasure
import FiniteRange.Games.SegmentErgodic

/-! O2: finite maximum over actual simple paths of length at most n,
including the empty path. Its adjusted value is nonnegative and
sublinear once the unrestricted averages converge below the charge. -/

open MeasureTheory Filter Topology

namespace FiniteRange.Games

noncomputable section

variable {X A : Type*} [AddCommGroup X] [DecidableEq X] [Fintype A] [Nonempty A]

def simpleWords (q : A → X) (x : X) (n : ℕ) : Finset (List A) := by
  classical
  exact ((Finset.range (n+1)).biUnion actionWords).filter (fun w => (pathVertices q x w).Nodup)

theorem mem_simpleWords (q : A → X) (x : X) (n : ℕ) (w : List A) :
    w∈simpleWords q x n ↔ w.length≤n∧(pathVertices q x w).Nodup := by
  classical
  simp [simpleWords,mem_actionWords]

instance simpleWords_nonempty (q : A → X) (x : X) (n : ℕ) : Nonempty ↥(simpleWords q x n) :=
  ⟨⟨[],(mem_simpleWords q x n []).mpr ⟨Nat.zero_le _,by simp [pathVertices]⟩⟩⟩

def simpleValue (q : A → X) (g : X → A → ℝ) (x : X) (n : ℕ) : ℝ :=
  finiteMax (fun w : ↥(simpleWords q x n) => pathReward q g x w)

theorem pathReward_le_simpleValue (q : A → X) (g : X → A → ℝ) (x : X) (n : ℕ)
    (w : List A) (hw : w.length≤n) (hs : (pathVertices q x w).Nodup) :
    pathReward q g x w≤simpleValue q g x n :=
  le_finiteMax (fun w : ↥(simpleWords q x n) => pathReward q g x w) ⟨w,(mem_simpleWords q x n w).mpr ⟨hw,hs⟩⟩

theorem simpleValue_attained (q : A → X) (g : X → A → ℝ) (x : X) (n : ℕ) :
    ∃ w : List A, w.length≤n∧(pathVertices q x w).Nodup∧pathReward q g x w=simpleValue q g x n := by
  let w := argmax (fun w : ↥(simpleWords q x n) => pathReward q g x w)
  exact ⟨w,(mem_simpleWords q x n w).mp w.property |>.1,
    (mem_simpleWords q x n w).mp w.property |>.2,rfl⟩

theorem simpleValue_nonneg (q : A → X) (g : X → A → ℝ) (x : X) (n : ℕ) :
    0≤simpleValue q g x n := pathReward_le_simpleValue q g x n [] (Nat.zero_le _) (by simp [pathVertices])

theorem pathReward_adjust (q : A → X) (g : X → A → ℝ) (a : ℝ) (x : X) (w : List A) :
    pathReward q (fun x i => g x i-a) x w=pathReward q g x w-a*w.length := by
  induction w generalizing x with
  | nil => simp [pathReward]
  | cons i w ih => simp only [pathReward,ih,List.length_cons,Nat.cast_succ]; ring

/-- Repeating a closed path proves its mean does not exceed any common
unrestricted horizon limit at its start. -/
theorem cycle_mean_bound (q : A → X) (g : X → A → ℝ) (rule : Rule) (x : X) (v : ℝ)
    (hc : Tendsto (fun n => (singlePlayerGame q g).average rule n x) atTop (𝓝 v))
    (w : List A) (hw : pathDisplacement q w=0) : pathReward q g x w≤v*w.length := by
  by_cases hz : w=[]
  · simp [hz,pathReward]
  have hl : 0<w.length := List.length_pos_iff.mpr hz
  let W : ℕ → List A := fun n => (List.replicate n w).flatten
  have hlen (n : ℕ) : (W n).length=n*w.length := by simp [W,List.length_flatten]
  have hdisp (n : ℕ) : pathDisplacement q (W n)=0 := by
    induction n with
    | zero => simp [W,pathDisplacement]
    | succ n ih =>
      have he : W (n+1)=w++W n := by simp [W,List.replicate_succ]
      rw [he,pathDisplacement_append,hw,ih,add_zero]
  have hpay (n : ℕ) : pathReward q g x (W n)=n*pathReward q g x w := by
    induction n with
    | zero => simp [W,pathReward]
    | succ n ih =>
      have he : W (n+1)=w++W n := by simp [W,List.replicate_succ]
      rw [he,pathReward_append,hw,add_zero,ih,Nat.cast_succ]
      ring
  have hlim : Tendsto (fun n : ℕ => (singlePlayerGame q g).average rule (n*w.length) x) atTop (𝓝 v) := by
    apply hc.comp
    exact tendsto_atTop.mpr (fun k => eventually_atTop.mpr ⟨k,fun n hn =>
      hn.trans (Nat.le_mul_of_pos_right n hl)⟩)
  have hlow : pathReward q g x w/w.length≤v := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h := singlePlayer_total_ge_path q g rule x (W n)
    rw [hpay,hlen] at h
    change pathReward q g x w/w.length≤(singlePlayerGame q g).total rule (n*w.length) x/(n*w.length:ℕ)
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    have hl' : (0:ℝ)<w.length := by exact_mod_cast hl
    rw [Nat.cast_mul,← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ hn').mpr (by linarith)) hl'.le
  exact (div_le_iff₀ (by exact_mod_cast hl)).mp hlow

/-- Cycle erasure makes above-limit unrestricted values imply a large
simple-path maximum after subtracting the additional charge. -/
theorem simpleValue_dominates (q : A → X) (g : X → A → ℝ) (rule : Rule) (v δ : ℝ)
    (hδ : 0≤δ) (hcycle : ∀ x w, pathDisplacement q w=0 → pathReward q g x w≤v*w.length)
    (x : X) (n : ℕ) :
    (singlePlayerGame q g).total rule n x-(v+δ)*n≤simpleValue q (fun x i => g x i-(v+δ)) x n := by
  obtain ⟨w,hw,he⟩ := singlePlayer_total_attained q g rule n x
  let f := fun x i => g x i-(v+δ)
  have hz (x : X) (w : List A) (hh : pathDisplacement q w=0) : pathReward q f x w≤0 := by
    rw [show pathReward q f x w=pathReward q g x w-(v+δ)*w.length from pathReward_adjust q g (v+δ) x w]
    nlinarith [hcycle x w hh,mul_nonneg hδ (Nat.cast_nonneg (α := ℝ) w.length)]
  obtain ⟨r,hr,_,hrsimple,hreward⟩ := cycle_erasure q f hz x w
  rw [show pathReward q f x w=pathReward q g x w-(v+δ)*w.length from pathReward_adjust q g (v+δ) x w,hw,he] at hreward
  exact hreward.trans (pathReward_le_simpleValue q f x n r (by omega) hrsimple)

theorem simpleValue_sublinear (q : A → X) (g : X → A → ℝ) (rule : Rule) (x : X) (v a : ℝ)
    (ha : v<a) (hc : Tendsto (fun n => (singlePlayerGame q g).average rule n x) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => simpleValue q (fun x i => g x i-a) x n/n) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hc).2 a ha)
  let f := fun x i => g x i-a
  let C := ∑ k ∈ Finset.range N, |(singlePlayerGame q g).total rule k x-a*k|
  have hC : 0≤C := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hbound (n : ℕ) : simpleValue q f x n≤C := by
    obtain ⟨w,hw,hs,he⟩ := simpleValue_attained q f x n
    rw [← he,show pathReward q f x w=pathReward q g x w-a*w.length from pathReward_adjust q g a x w]
    have hp := singlePlayer_total_ge_path q g rule x w
    by_cases hk : w.length<N
    · exact (sub_le_sub_right hp _).trans ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun k => |(singlePlayerGame q g).total rule k x-a*k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hk)))
    · have hh := hN w.length (le_of_not_gt hk)
      by_cases hz : w.length=0
      · simp [List.length_eq_zero_iff.mp hz,pathReward,Game.total,hC]
      · have hl : (0:ℝ)<w.length := by exact_mod_cast Nat.pos_of_ne_zero hz
        have hh' := (div_lt_iff₀ hl).mp hh
        linarith
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (simpleValue_nonneg q f x n) (Nat.cast_nonneg _))
    (Eventually.of_forall fun n => div_le_div_of_nonneg_right (hbound n) (Nat.cast_nonneg _))
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

end
end FiniteRange.Games
