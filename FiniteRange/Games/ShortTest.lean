import FiniteRange.Games.Crossing
import FiniteRange.Games.Route
import Mathlib.Data.Int.Interval

/-! ## C4: absence of bottom and inward strip crossings excludes deep descents -/

namespace FiniteRange.Games.Counterexample

noncomputable section

/-- Reverse a witnessing open descent into an upward open path. -/
theorem Descendant.upPath {ω : PlaneSite → Bool → Bool} {root x : PlaneSite}
    (h : Descendant ω root x) :
    ∃ P : UpPath (height x) (height root), P.IsOpen ω ∧
      height x ≤ height root ∧ P.pos (height x) = x ∧ P.pos (height root) = root := by
  induction h with
  | root_mem =>
    let P : UpPath (height root) (height root) :=
      ⟨fun _ => root, fun t ht ht' => by omega, fun t ht ht' => by omega⟩
    exact ⟨P,fun t ht ht' => by omega,le_rfl,rfl,rfl⟩
  | @down z hz i hi ih =>
    obtain ⟨Q,hQ,hzr,hstart,hend⟩ := ih
    have hd := height_downward z i
    let P : UpPath (height (z-upward i)) (height root) := {
      pos := fun t => if t < height z then z-upward i else Q.pos t
      height_eq := by
        intro t ht ht'
        split
        · omega
        · exact Q.height_eq t (by omega) ht'
      step := by
        intro t ht ht'
        by_cases ht₁ : t < height z
        · have he : t+1 = height z := by omega
          refine ⟨i,?_⟩
          rw [if_pos ht₁, he, if_neg (lt_irrefl _), hstart, sub_add_cancel]
        · rw [if_neg ht₁, if_neg (by omega)]
          exact Q.step t (by omega) ht' }
    refine ⟨P, ?_, by omega, ?_, ?_⟩
    · intro t ht ht'
      change ∃ j, (if t+1 < height z then z-upward i else Q.pos (t+1)) =
        (if t < height z then z-upward i else Q.pos t)+upward j ∧
        ω (if t+1 < height z then z-upward i else Q.pos (t+1)) j = true
      by_cases ht₁ : t < height z
      · have he : t+1 = height z := by omega
        refine ⟨i,?_⟩
        rw [if_pos ht₁, he, if_neg (lt_irrefl _), hstart, sub_add_cancel]
        exact ⟨rfl,hi⟩
      · rw [if_neg ht₁, if_neg (by omega)]
        exact hQ t (by omega) ht'
    · change (if height (z-upward i) < height z then z-upward i
        else Q.pos (height (z-upward i))) = z-upward i
      rw [if_pos (by omega)]
    · change (if height root < height z then z-upward i else Q.pos (height root)) = root
      rw [if_neg (not_lt_of_ge hzr),hend]

/-- Integer unit steps cannot jump over an intermediate integer. -/
private theorem integer_hit_level (f : ℤ → ℤ) (lo hi level : ℤ) (hlo : lo ≤ hi)
    (hstep : ∀ t, lo ≤ t → t < hi → f (t+1)-f t ≤ 1)
    (h₁ : f lo ≤ level) (h₂ : level ≤ f hi) :
    ∃ t, lo ≤ t ∧ t ≤ hi ∧ f t = level := by
  have he : ∀ t : ℤ, Even (2*(f t-level)) := fun t => ⟨f t-level, by omega⟩
  obtain ⟨t,ht,ht',hz⟩ := even_integer_intermediate (fun t => 2*(f t-level)) lo hi hlo
    (fun t _ _ => he t) (fun t ht ht' => by have h := hstep t ht ht'; omega)
    (by omega) (by omega)
  exact ⟨t,ht,ht',by omega⟩

/-- If a path goes from at or left of the left side to at or right of
the right side, there is a subpath between the two sides staying in the
strip. Use the first hit of the right side and the last preceding hit
of the left side. -/
theorem integer_cross_segment (f : ℤ → ℤ) (lo hi left right : ℤ) (hlo : lo ≤ hi)
    (hlr : left ≤ right) (hstep : ∀ t, lo ≤ t → t < hi → f (t+1)-f t ≤ 1)
    (h₁ : f lo ≤ left) (h₂ : right ≤ f hi) :
    ∃ s t, lo ≤ s ∧ s ≤ t ∧ t ≤ hi ∧ f s = left ∧ f t = right ∧
      ∀ u, s ≤ u → u ≤ t → left ≤ f u ∧ f u ≤ right := by
  classical
  let Hright := (Finset.Icc lo hi).filter (fun t => f t = right)
  obtain ⟨v,hv,hv',hvr⟩ := integer_hit_level f lo hi right hlo hstep (h₁.trans hlr) h₂
  have hvH : v ∈ Hright := by simp [Hright,hv,hv',hvr]
  obtain ⟨t,ht,htmin⟩ := Finset.exists_min_image Hright id ⟨v,hvH⟩
  have ht' : (lo ≤ t ∧ t ≤ hi) ∧ f t = right := by simpa [Hright] using ht
  obtain ⟨w,hw,hw',hwleft⟩ := integer_hit_level f lo t left ht'.1.1
    (fun u hu hu' => hstep u hu (hu'.trans_le ht'.1.2)) h₁ (ht'.2 ▸ hlr)
  let Hleft := (Finset.Icc lo t).filter (fun s => f s = left)
  have hwH : w ∈ Hleft := by simp [Hleft,hw,hw',hwleft]
  obtain ⟨s,hs,hsmax⟩ := Finset.exists_max_image Hleft id ⟨w,hwH⟩
  have hs' : (lo ≤ s ∧ s ≤ t) ∧ f s = left := by simpa [Hleft] using hs
  refine ⟨s,t,hs'.1.1,hs'.1.2,ht'.1.2,hs'.2,ht'.2,?_⟩
  intro u hsu hut
  constructor
  · by_contra! hu
    obtain ⟨r,hur,hrt,hr⟩ := integer_hit_level f u t left hut
      (fun v hv hv' => hstep v (hs'.1.1.trans (hsu.trans hv)) (hv'.trans_le ht'.1.2))
      hu.le (ht'.2 ▸ hlr)
    have hrH : r ∈ Hleft := by simp [Hleft,hs'.1.1.trans (hsu.trans hur),hrt,hr]
    have hmax : r ≤ s := hsmax r hrH
    have he : r = u := by omega
    subst r
    omega
  · by_contra! hu
    obtain ⟨r,hsr,hru,hr⟩ := integer_hit_level f s u right hsu
      (fun v hv hv' => hstep v (hs'.1.1.trans hv) ((hv'.trans_le hut).trans_le ht'.1.2))
      (hs'.2 ▸ hlr) hu.le
    have hrH : r ∈ Hright := by simp [Hright,hs'.1.1.trans hsr,hru.trans (hut.trans ht'.1.2),hr]
    have hmin : t ≤ r := htmin r hrH
    have he : t = u := by omega
    subst u
    omega

/-- Truncate an open upward path to a left-to-right crossing of a strip. -/
theorem horizontal_right_of_path {ω : PlaneSite → Bool → Bool} {lo hi left right : ℤ}
    (P : UpPath lo hi) (hP : P.IsOpen ω) (hlo : lo ≤ hi) (hlr : left ≤ right)
    (h₁ : transverse (P.pos lo) ≤ left) (h₂ : right ≤ transverse (P.pos hi)) :
    HorizontalCross ω left right lo hi true := by
  obtain ⟨s,t,hs,hst,ht,hstart,hend,hstrip⟩ := integer_cross_segment
    (fun t => transverse (P.pos t)) lo hi left right hlo hlr
      (fun t ht ht' => by have h := P.transverse_step t ht ht'; omega) h₁ h₂
  exact ⟨s,t,hs,hst,ht,P.restrict hs ht,UpPath.restrict_open hP hs ht,hstrip,⟨hstart,hend⟩⟩

/-- The same argument after reversing the sign of the transverse coordinate. -/
theorem horizontal_left_of_path {ω : PlaneSite → Bool → Bool} {lo hi left right : ℤ}
    (P : UpPath lo hi) (hP : P.IsOpen ω) (hlo : lo ≤ hi) (hlr : left ≤ right)
    (h₁ : right ≤ transverse (P.pos lo)) (h₂ : transverse (P.pos hi) ≤ left) :
    HorizontalCross ω left right lo hi false := by
  obtain ⟨s,t,hs,hst,ht,hstart,hend,hstrip⟩ := integer_cross_segment
    (fun t => -transverse (P.pos t)) lo hi (-right) (-left) hlo (by omega)
      (fun t ht ht' => by have h := P.transverse_step t ht ht'; omega) (by omega) (by omega)
  refine ⟨s,t,hs,hst,ht,P.restrict hs ht,UpPath.restrict_open hP hs ht,?_,?_⟩
  · intro u hu hu'
    have h := hstrip u hu hu'
    change -right ≤ -transverse (P.pos u) ∧ -transverse (P.pos u) ≤ -left at h
    change left ≤ transverse (P.pos u) ∧ transverse (P.pos u) ≤ right
    exact ⟨by omega,by omega⟩
  · change -transverse (P.pos s) = -right at hstart
    change -transverse (P.pos t) = -left at hend
    change transverse (P.pos s) = right ∧ transverse (P.pos t) = left
    exact ⟨by omega,by omega⟩

theorem horizontal_enlarge_time {ω : PlaneSite → Bool → Bool} {left right lo hi lo' hi' : ℤ}
    {dir : Bool} (h : HorizontalCross ω left right lo hi dir) (hl : lo' ≤ lo) (hh : hi ≤ hi') :
    HorizontalCross ω left right lo' hi' dir := by
  obtain ⟨s,t,hs,hst,ht,P,hP,hstrip,hends⟩ := h
  exact ⟨s,t,hl.trans hs,hst,ht.trans hh,P,hP,hstrip,hends⟩

/-- The C4 geometric exclusion: no vertical crossing in the spanning bottom
rectangle and no inward crossing of either side strip exclude a descent
from the central gap to the bottom. -/
theorem short_test_no_descent (ω : PlaneSite → Bool → Bool)
    {outerLeft innerLeft innerRight outerRight bottom cut top : ℤ}
    (hl : outerLeft ≤ innerLeft) (hm : innerLeft ≤ innerRight) (hr : innerRight ≤ outerRight)
    (hbc : bottom ≤ cut)
    (hV : ¬ VerticalCross ω outerLeft outerRight bottom cut)
    (hL : ¬ HorizontalCross ω outerLeft innerLeft bottom top true)
    (hR : ¬ HorizontalCross ω innerRight outerRight bottom top false)
    (root : PlaneSite) (ht : cut ≤ height root) (htt : height root ≤ top)
    (hleft : innerLeft ≤ transverse root) (hright : transverse root ≤ innerRight)
    (y : PlaneSite) (hd : Descendant ω root y) :
    height y ≠ bottom := by
  intro hy
  obtain ⟨P,hP,horder,hstart,hend⟩ := hd.upPath
  by_cases hstrip : ∀ t, bottom ≤ t → t ≤ cut →
    outerLeft ≤ transverse (P.pos t) ∧ transverse (P.pos t) ≤ outerRight
  · let P' := P.restrict (by omega : height y ≤ bottom) ht
    exact hV ⟨P',UpPath.restrict_open hP _ _,hstrip⟩
  · simp only [not_forall, _root_.not_imp] at hstrip
    obtain ⟨s,hs,hs',hbad⟩ := hstrip
    have hst : s ≤ height root := hs'.trans ht
    let P' := P.restrict (by omega : height y ≤ s) (le_rfl : height root ≤ height root)
    have hP' := UpPath.restrict_open hP (by omega : height y ≤ s) le_rfl
    by_cases hpos : transverse (P.pos s) < outerLeft
    · have hcross := horizontal_right_of_path P' hP' hst hl hpos.le (by change innerLeft ≤ transverse (P.pos (height root)); rw [hend]; exact hleft)
      exact hL (horizontal_enlarge_time hcross hs htt)
    · have hpos' : outerRight < transverse (P.pos s) := by
        by_contra! h
        exact hbad ⟨le_of_not_gt hpos,h⟩
      have hcross := horizontal_left_of_path P' hP' hst hr hpos'.le (by change transverse (P.pos (height root)) ≤ innerRight; rw [hend]; exact hright)
      exact hR (horizontal_enlarge_time hcross hs htt)

end
end FiniteRange.Games.Counterexample
