import FiniteRange.Games.Percolation

/-! ## C3: rectangle crossings and their deterministic gluing -/

namespace FiniteRange.Games.Counterexample

noncomputable section

def VerticalCross (ω : PlaneSite → Bool → Bool) (left right bottom top : ℤ) : Prop :=
  ∃ P : UpPath bottom top, P.IsOpen ω ∧ P.InStrip left right

def HorizontalCross (ω : PlaneSite → Bool → Bool) (left right bottom top : ℤ)
    (rightward : Bool) : Prop :=
  ∃ s t : ℤ, bottom ≤ s ∧ s ≤ t ∧ t ≤ top ∧
    ∃ P : UpPath s t, P.IsOpen ω ∧ P.InStrip left right ∧
      (if rightward then transverse (P.pos s) = left ∧ transverse (P.pos t) = right
       else transverse (P.pos s) = right ∧ transverse (P.pos t) = left)

theorem UpPath.splice_inStrip {lo₁ hi₁ lo₂ hi₂ : ℤ}
    {P : UpPath lo₁ hi₁} {Q : UpPath lo₂ hi₂} {left right : ℤ}
    (hP : P.InStrip left right) (hQ : Q.InStrip left right) (t : ℤ)
    (ht₁ : lo₁ ≤ t) (ht₁' : t ≤ hi₁) (ht₂ : lo₂ ≤ t) (ht₂' : t ≤ hi₂)
    (hmeet : P.pos t = Q.pos t) :
    (P.splice Q t ht₁ ht₁' ht₂ ht₂' hmeet).InStrip left right := by
  intro s hs hs'
  change left ≤ transverse (if s ≤ t then P.pos s else Q.pos s) ∧
    transverse (if s ≤ t then P.pos s else Q.pos s) ≤ right
  split
  · exact hP s hs (by omega)
  · exact hQ s (by omega) hs'

/-- If P and Q stay strictly ordered across the common height interval,
a horizontal connector directed from the side of P towards Q meets
them in the required order. -/
private theorem join_right {ω : PlaneSite → Bool → Bool} {left right lo₁ hi₁ lo₂ hi₂ s t : ℤ}
    {P : UpPath lo₁ hi₁} {Q : UpPath lo₂ hi₂} {C : UpPath s t}
    (hP : P.IsOpen ω) (hQ : Q.IsOpen ω) (hC : C.IsOpen ω)
    (hPs : P.InStrip left right) (hQs : Q.InStrip left right) (hCs : C.InStrip left right)
    (hs : s ≤ t) (hlo₁ : lo₁ ≤ s) (hlo₂ : lo₂ ≤ s) (hhi₁ : t ≤ hi₁) (hhi₂ : t ≤ hi₂)
    (hstart : transverse (C.pos s) = left) (hend : transverse (C.pos t) = right)
    (horder : ∀ u, s ≤ u → u ≤ t → transverse (P.pos u) < transverse (Q.pos u)) :
    VerticalCross ω left right lo₁ hi₂ := by
  have hstartQ : transverse (C.pos s) ≤ transverse (Q.pos s) := by
    rw [hstart]
    exact (hQs s hlo₂ (hs.trans hhi₂)).1
  have hendQ : transverse (Q.pos t) ≤ transverse (C.pos t) := by
    rw [hend]
    exact (hQs t (hlo₂.trans hs) hhi₂).2
  obtain ⟨u,hsu,hut,hu⟩ := paths_meet C Q le_rfl hlo₂ le_rfl hhi₂ hs hstartQ hendQ
  have hstartP : transverse (C.pos s) ≤ transverse (P.pos s) := by
    rw [hstart]
    exact (hPs s hlo₁ (hs.trans hhi₁)).1
  have hendP : transverse (P.pos u) ≤ transverse (C.pos u) := by
    rw [hu]
    exact (horder u hsu hut).le
  obtain ⟨v,hsv,hvu,hv⟩ := paths_meet C P le_rfl hlo₁ hut
    (hut.trans hhi₁) hsu hstartP hendP
  let R := P.splice C v (hlo₁.trans hsv) (hvu.trans (hut.trans hhi₁))
    hsv (hvu.trans hut) hv.symm
  have hR : R.IsOpen ω := UpPath.splice_open hP hC _ _ _ _ _ _
  have hRs : R.InStrip left right := UpPath.splice_inStrip hPs hCs _ _ _ _ _ _
  have hRu : R.pos u = Q.pos u := by
    change (if u ≤ v then P.pos u else C.pos u) = Q.pos u
    by_cases h : u ≤ v
    · have h' : u = v := le_antisymm h hvu
      subst u
      simpa [hv] using hu
    · simpa [h] using hu
  exact ⟨R.splice Q u (hlo₁.trans hsu) hut (hlo₂.trans hsu) (hut.trans hhi₂) hRu,
    UpPath.splice_open hR hQ _ _ _ _ _ _, UpPath.splice_inStrip hRs hQs _ _ _ _ _ _⟩

private theorem join_left {ω : PlaneSite → Bool → Bool} {left right lo₁ hi₁ lo₂ hi₂ s t : ℤ}
    {P : UpPath lo₁ hi₁} {Q : UpPath lo₂ hi₂} {C : UpPath s t}
    (hP : P.IsOpen ω) (hQ : Q.IsOpen ω) (hC : C.IsOpen ω)
    (hPs : P.InStrip left right) (hQs : Q.InStrip left right) (hCs : C.InStrip left right)
    (hs : s ≤ t) (hlo₁ : lo₁ ≤ s) (hlo₂ : lo₂ ≤ s) (hhi₁ : t ≤ hi₁) (hhi₂ : t ≤ hi₂)
    (hstart : transverse (C.pos s) = right) (hend : transverse (C.pos t) = left)
    (horder : ∀ u, s ≤ u → u ≤ t → transverse (Q.pos u) < transverse (P.pos u)) :
    VerticalCross ω left right lo₁ hi₂ := by
  have hstartQ : transverse (Q.pos s) ≤ transverse (C.pos s) := by
    rw [hstart]
    exact (hQs s hlo₂ (hs.trans hhi₂)).2
  have hendQ : transverse (C.pos t) ≤ transverse (Q.pos t) := by
    rw [hend]
    exact (hQs t (hlo₂.trans hs) hhi₂).1
  obtain ⟨u,hsu,hut,hu⟩ := paths_meet Q C hlo₂ le_rfl hhi₂ le_rfl hs hstartQ hendQ
  have hstartP : transverse (P.pos s) ≤ transverse (C.pos s) := by
    rw [hstart]
    exact (hPs s hlo₁ (hs.trans hhi₁)).2
  have hendP : transverse (C.pos u) ≤ transverse (P.pos u) := by
    rw [← hu]
    exact (horder u hsu hut).le
  obtain ⟨v,hsv,hvu,hv⟩ := paths_meet P C hlo₁ le_rfl (hut.trans hhi₁)
    hut hsu hstartP hendP
  let R := P.splice C v (hlo₁.trans hsv) (hvu.trans (hut.trans hhi₁))
    hsv (hvu.trans hut) hv
  have hR : R.IsOpen ω := UpPath.splice_open hP hC _ _ _ _ _ _
  have hRs : R.InStrip left right := UpPath.splice_inStrip hPs hCs _ _ _ _ _ _
  have hRu : R.pos u = Q.pos u := by
    change (if u ≤ v then P.pos u else C.pos u) = Q.pos u
    by_cases h : u ≤ v
    · have h' : u = v := le_antisymm h hvu
      subst u
      simpa [hv] using hu.symm
    · simpa [h] using hu.symm
  exact ⟨R.splice Q u (hlo₁.trans hsu) hut (hlo₂.trans hsu) (hut.trans hhi₂) hRu,
    UpPath.splice_open hR hQ _ _ _ _ _ _, UpPath.splice_inStrip hRs hQs _ _ _ _ _ _⟩

/-- Vertical paths in two overlapping rectangles either meet directly, or
remain ordered. The connector in the appropriate direction glues them. -/
theorem vertical_join (ω : PlaneSite → Bool → Bool) {left right lo₁ hi₁ lo₂ hi₂ a b : ℤ}
    (hlo₁ : lo₁ ≤ a) (hlo₂ : lo₂ ≤ a) (hhi₁ : b ≤ hi₁) (hhi₂ : b ≤ hi₂) (_hab : a ≤ b)
    (hV₁ : VerticalCross ω left right lo₁ hi₁) (hV₂ : VerticalCross ω left right lo₂ hi₂)
    (hR : HorizontalCross ω left right a b true) (hL : HorizontalCross ω left right a b false) :
    VerticalCross ω left right lo₁ hi₂ := by
  obtain ⟨P,hP,hPs⟩ := hV₁
  obtain ⟨Q,hQ,hQs⟩ := hV₂
  by_cases hm : ∃ t, a ≤ t ∧ t ≤ b ∧ P.pos t = Q.pos t
  · obtain ⟨t,hat,htb,ht⟩ := hm
    exact ⟨P.splice Q t (hlo₁.trans hat) (htb.trans hhi₁) (hlo₂.trans hat) (htb.trans hhi₂) ht,
      UpPath.splice_open hP hQ _ _ _ _ _ _, UpPath.splice_inStrip hPs hQs _ _ _ _ _ _⟩
  · rcases le_total (transverse (P.pos a)) (transverse (Q.pos a)) with h | h
    · have ho : ∀ u, a ≤ u → u ≤ b → transverse (P.pos u) < transverse (Q.pos u) := by
        intro u hau hub
        by_contra! hu
        obtain ⟨v,hav,hvu,hv⟩ := paths_meet P Q hlo₁ hlo₂ (hub.trans hhi₁) (hub.trans hhi₂) hau h hu
        exact hm ⟨v,hav,hvu.trans hub,hv⟩
      obtain ⟨s,t,has,hst,htb,C,hC,hCs,hends⟩ := hR
      have hend : transverse (C.pos s) = left ∧ transverse (C.pos t) = right := hends
      exact join_right hP hQ hC hPs hQs hCs hst (hlo₁.trans has) (hlo₂.trans has)
        (htb.trans hhi₁) (htb.trans hhi₂) hend.1 hend.2 (fun u hsu hut => ho u (has.trans hsu) (hut.trans htb))
    · have ho : ∀ u, a ≤ u → u ≤ b → transverse (Q.pos u) < transverse (P.pos u) := by
        intro u hau hub
        by_contra! hu
        obtain ⟨v,hav,hvu,hv⟩ := paths_meet Q P hlo₂ hlo₁ (hub.trans hhi₂) (hub.trans hhi₁) hau h hu
        exact hm ⟨v,hav,hvu.trans hub,hv.symm⟩
      obtain ⟨s,t,has,hst,htb,C,hC,hCs,hends⟩ := hL
      have hend : transverse (C.pos s) = right ∧ transverse (C.pos t) = left := hends
      exact join_left hP hQ hC hPs hQs hCs hst (hlo₁.trans has) (hlo₂.trans has)
        (htb.trans hhi₁) (htb.trans hhi₂) hend.1 hend.2 (fun u hsu hut => ho u (has.trans hsu) (hut.trans htb))

/-- The tall-rectangle stacking in C3, using N+1 vertical rectangles of
height 3m and 2N horizontal connectors of height m. -/
theorem vertical_stack (ω : PlaneSite → Bool → Bool) (left right m : ℤ) (hm : 0 ≤ m) (N : ℕ)
    (hV : ∀ i : ℕ, i ≤ N → VerticalCross ω left right (i*m) ((i+3)*m))
    (hH : ∀ i : ℕ, i < N → ∀ dir : Bool, HorizontalCross ω left right ((i+1)*m) ((i+2)*m) dir) :
    VerticalCross ω left right 0 ((N+3)*m) := by
  induction N with
  | zero => simpa using hV 0 le_rfl
  | succ N ih =>
    have hPrev := ih (fun i hi => hV i hi.step) (fun i hi => hH i (hi.trans (Nat.lt_succ_self _)))
    have hNext := hV (N+1) le_rfl
    refine vertical_join ω (a := ((N:ℤ)+1)*m) (b := ((N:ℤ)+2)*m)
      (lo₂ := ((N:ℤ)+1)*m) (hi₁ := ((N:ℤ)+3)*m)
      (by positivity) le_rfl (by nlinarith) (by push_cast; nlinarith) (by nlinarith)
      hPrev hNext ?_ ?_
    · exact hH N (Nat.lt_succ_self N) true
    · exact hH N (Nat.lt_succ_self N) false

end
end FiniteRange.Games.Counterexample
