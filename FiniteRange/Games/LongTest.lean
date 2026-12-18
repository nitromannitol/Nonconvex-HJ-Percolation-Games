import FiniteRange.Games.Crossing

/-! ## C3: the two strips and their bridge force encounter with a long descent -/

namespace FiniteRange.Games.Counterexample

noncomputable section

/-- Failing the recursive encounter condition produces a search path that
avoids the target at every vertex up to the prescribed age. -/
theorem not_encounter_path (goal : PlaneSite → Prop) (n : ℕ) (x : PlaneSite)
    (h : ¬ EncounterWithin upward goal x n) :
    ∃ P : UpPath (height x) (height x+n),
      P.pos (height x) = x ∧ ∀ t, height x ≤ t → t ≤ height x+n → ¬ goal (P.pos t) := by
  induction n generalizing x with
  | zero =>
    let P : UpPath (height x) (height x+((0:ℕ):ℤ)) :=
      ⟨fun _ => x, fun t ht ht' => by omega, fun t ht ht' => by omega⟩
    refine ⟨P, rfl, ?_⟩
    intro t _ _
    exact h
  | succ n ih =>
    have hh : ¬ goal x ∧ ∃ i, ¬ EncounterWithin upward goal (x+upward i) n := by
      simpa only [EncounterWithin, not_or, not_forall] using h
    obtain ⟨i, hi⟩ := hh.2
    obtain ⟨Q,hQstart,hQ⟩ := ih (x+upward i) hi
    have hheight : height (x+upward i) = height x+1 := by rw [height_add, height_upward]
    let P : UpPath (height x) (height x+((n+1:ℕ):ℤ)) :=
      { pos := fun t => if t ≤ height x then x else Q.pos t
        height_eq := by
          intro t ht ht'
          split
          · omega
          · exact Q.height_eq t (by omega) (by omega)
        step := by
          intro t ht ht'
          by_cases h' : t = height x
          · subst t
            refine ⟨i,?_⟩
            simp only [if_neg (show ¬ height x+1 ≤ height x by omega), if_pos le_rfl]
            rwa [← hheight]
          · simp only [if_neg (show ¬ t ≤ height x by omega), if_neg (show ¬ t+1 ≤ height x by omega)]
            exact Q.step t (by omega) (by omega) }
    refine ⟨P, by simp [P], ?_⟩
    intro t ht ht'
    change ¬ goal (if t ≤ height x then x else Q.pos t)
    split
    · exact hh.1
    · exact hQ t (by omega) (by omega)

/-- Two disjoint vertical strips, connected from left to right above the
starting heights, give two open paths from the bottom that meet. The
joined left path coincides with the original left path below the bridge. -/
theorem bridge_meeting {ω : PlaneSite → Bool → Bool} {bottom top bridge left right : ℤ}
    (P Q : UpPath bottom top)
    (hP : P.IsOpen ω) (_hQ : Q.IsOpen ω)
    (hordered : ∀ t, bottom ≤ t → t ≤ top → transverse (P.pos t) < transverse (Q.pos t))
    (hPleft : ∀ t, bottom ≤ t → t ≤ top → left ≤ transverse (P.pos t))
    (hQright : ∀ t, bottom ≤ t → t ≤ top → transverse (Q.pos t) ≤ right)
    (hbot : bottom ≤ bridge)
    (hbridge : HorizontalCross ω left right bridge top true) :
    ∃ t, bridge ≤ t ∧ t ≤ top ∧
      ∃ R : UpPath bottom t, R.IsOpen ω ∧ R.pos t = Q.pos t ∧
        ∀ s, bottom ≤ s → s ≤ bridge → R.pos s = P.pos s := by
  obtain ⟨s,e,hbs,hse,het,C,hC,_,hends⟩ := hbridge
  have hend : transverse (C.pos s) = left ∧ transverse (C.pos e) = right := hends
  have hCQ₁ : transverse (C.pos s) ≤ transverse (Q.pos s) := by
    rw [hend.1]
    exact (hPleft s (hbot.trans hbs) (hse.trans het)).trans
      (hordered s (hbot.trans hbs) (hse.trans het)).le
  have hCQ₂ : transverse (Q.pos e) ≤ transverse (C.pos e) := by
    rw [hend.2]
    exact hQright e (hbot.trans (hbs.trans hse)) het
  obtain ⟨t,hst,hte,ht⟩ := paths_meet C Q le_rfl (hbot.trans hbs) le_rfl het hse hCQ₁ hCQ₂
  have hCP₁ : transverse (C.pos s) ≤ transverse (P.pos s) := by
    rw [hend.1]
    exact hPleft s (hbot.trans hbs) (hse.trans het)
  have hCP₂ : transverse (P.pos t) ≤ transverse (C.pos t) := by
    rw [ht]
    exact (hordered t (hbot.trans (hbs.trans hst)) (hte.trans het)).le
  obtain ⟨v,hsv,hvt,hv⟩ := paths_meet C P le_rfl (hbot.trans hbs) hte
    (hte.trans het) hst hCP₁ hCP₂
  let C' : UpPath s t := C.restrict le_rfl hte
  have hC' : C'.IsOpen ω := UpPath.restrict_open hC le_rfl hte
  let R := P.splice C' v (hbot.trans (hbs.trans hsv)) (hvt.trans (hte.trans het))
    hsv hvt hv.symm
  refine ⟨t,hbs.trans hst,hte.trans het,R,UpPath.splice_open hP hC' _ _ _ _ _ _,?_,?_⟩
  · change (if t ≤ v then P.pos t else C.pos t) = Q.pos t
    by_cases h : t ≤ v
    · have heq : t = v := le_antisymm h hvt
      subst t
      simpa [hv] using ht
    · simpa [h] using ht
  · intro h _ hh
    change (if h ≤ v then P.pos h else C.pos h) = P.pos h
    rw [if_pos (hh.trans (hbs.trans hsv))]

/-- If an open path from the bottom reaches the point at height t,
it supplies every descent length no greater than t-bottom. -/
theorem descent_at_height {ω : PlaneSite → Bool → Bool} {bottom top : ℤ}
    (P : UpPath bottom top) (hP : P.IsOpen ω) {t : ℤ} (hbt : bottom ≤ t) (htt : t ≤ top)
    (k : ℕ) (hk : (k:ℤ) ≤ t-bottom) :
    HasDescent upward ω (P.pos t) k := by
  let n := (t-bottom).toNat
  have hn : (n:ℤ) = t-bottom := Int.toNat_of_nonneg (by omega)
  have hheight : bottom+(n:ℤ) = t := by omega
  have h := P.descent hP n (by rwa [hheight])
  rw [hheight] at h
  exact HasDescent.prefix upward ω (by exact_mod_cast (show (k:ℤ) ≤ n by omega)) h

/-- Pathwise long-test bound. The start is between the strips below the
bridge, and k is no greater than its height above the bottom. Every
upward search path hits an open descent of length at least k by the top. -/
theorem long_test_encounter {ω : PlaneSite → Bool → Bool} {bottom top bridge left right : ℤ}
    (P Q : UpPath bottom top)
    (hP : P.IsOpen ω) (hQ : Q.IsOpen ω)
    (hordered : ∀ t, bottom ≤ t → t ≤ top → transverse (P.pos t) < transverse (Q.pos t))
    (hPleft : ∀ t, bottom ≤ t → t ≤ top → left ≤ transverse (P.pos t))
    (hQright : ∀ t, bottom ≤ t → t ≤ top → transverse (Q.pos t) ≤ right)
    (hbot : bottom ≤ bridge) (hbridge : HorizontalCross ω left right bridge top true)
    (x : PlaneSite) (hxb : bottom ≤ height x) (hxt : height x ≤ bridge)
    (hxP : transverse (P.pos (height x)) ≤ transverse x)
    (hxQ : transverse x ≤ transverse (Q.pos (height x)))
    (k : ℕ) (hk : (k:ℤ) ≤ height x-bottom) :
    EncounterWithin upward (fun y => HasDescent upward ω y k) x (top-height x).toNat := by
  by_contra h
  obtain ⟨t,htb,htt,R,hR,hRt,hRbefore⟩ :=
    bridge_meeting P Q hP hQ hordered hPleft hQright hbot hbridge
  obtain ⟨B,hBstart,hB⟩ := not_encounter_path _ (top-height x).toNat x h
  have htopt : height x+((top-height x).toNat:ℤ) = top := by omega
  have hxt' : height x ≤ t := hxt.trans htb
  have hBtop : t ≤ height x+((top-height x).toNat:ℤ) := by rwa [htopt]
  rcases le_total (transverse (B.pos t)) (transverse (Q.pos t)) with hleft | hright
  · have hstart : transverse (R.pos (height x)) ≤ transverse (B.pos (height x)) := by
      rwa [hBstart, hRbefore (height x) hxb hxt]
    have hend : transverse (B.pos t) ≤ transverse (R.pos t) := by rwa [hRt]
    obtain ⟨s,hs,hs',heq⟩ := paths_meet R B hxb le_rfl le_rfl hBtop hxt' hstart hend
    have hsdesc := descent_at_height R hR (hxb.trans hs) hs' k (by omega)
    exact hB s hs (hs'.trans hBtop) (heq ▸ hsdesc)
  · have hstart : transverse (B.pos (height x)) ≤ transverse (Q.pos (height x)) := by rwa [hBstart]
    obtain ⟨s,hs,hs',heq⟩ := paths_meet B Q le_rfl hxb hBtop htt hxt' hstart hright
    have hsdesc := descent_at_height Q hQ (hxb.trans hs) (hs'.trans htt) k (by omega)
    exact hB s hs (hs'.trans hBtop) (heq.symm ▸ hsdesc)

end
end FiniteRange.Games.Counterexample
