import FiniteRange.Games.EventGeometry
import FiniteRange.Games.LongTest

/-! C3–C5: the actual long and short rectangle tests, with their deterministic
horizon and discount estimates and local finite bond supports. -/

open Filter Topology

namespace FiniteRange.Games.Counterexample

noncomputable section

/-- Both long vertical strips and a bridge between them. -/
def LongTest (ω : BondField PlaneSite) (a W m L : ℤ) : Prop :=
  VerticalCross ω (-a-W) (-a) (-L*m) (2*m) ∧
  VerticalCross ω a (a+W) (-L*m) (2*m) ∧
  HorizontalCross ω (-a-W) (a+W) m (2*m) true

/-- Absence of the spanning bottom crossing and the two inward crossings. -/
def ShortTest (ω : BondField PlaneSite) (a W m L : ℤ) : Prop :=
  ¬ VerticalCross ω (-a-W) (a+W) (-2*m) (-m) ∧
  ¬ HorizontalCross ω (-a-W) (-a) (-2*m) (L*m) true ∧
  ¬ HorizontalCross ω a (a+W) (-2*m) (L*m) false

def longSupport (a W m L : ℤ) : Finset (PlaneSite×Bool) :=
  rectangleSupport (-a-W) (-a) (-L*m) (2*m) ∪
    rectangleSupport a (a+W) (-L*m) (2*m) ∪
    rectangleSupport (-a-W) (a+W) m (2*m)

def shortSupport (a W m L : ℤ) : Finset (PlaneSite×Bool) :=
  rectangleSupport (-a-W) (a+W) (-2*m) (-m) ∪
    rectangleSupport (-a-W) (-a) (-2*m) (L*m) ∪
    rectangleSupport a (a+W) (-2*m) (L*m)

theorem LongTest_readsOnly (a W m L : ℤ) :
    ReadsOnly {ω | LongTest ω a W m L} (longSupport a W m L) := by
  intro ω ω' h
  exact and_congr
    (vertical_readsOnly (-a-W) (-a) (-L*m) (2*m) ω ω'
      (fun a ha => h a (Finset.mem_union_left _ (Finset.mem_union_left _ ha))))
    (and_congr
      (vertical_readsOnly a (a+W) (-L*m) (2*m) ω ω'
        (fun a ha => h a (Finset.mem_union_left _ (Finset.mem_union_right _ ha))))
      (horizontal_readsOnly (-a-W) (a+W) m (2*m) true ω ω'
        (fun a ha => h a (Finset.mem_union_right _ ha))))

theorem ShortTest_readsOnly (a W m L : ℤ) :
    ReadsOnly {ω | ShortTest ω a W m L} (shortSupport a W m L) := by
  intro ω ω' h
  exact and_congr
    (not_congr (vertical_readsOnly (-a-W) (a+W) (-2*m) (-m) ω ω'
      (fun a ha => h a (Finset.mem_union_left _ (Finset.mem_union_left _ ha)))))
    (and_congr
      (not_congr (horizontal_readsOnly (-a-W) (-a) (-2*m) (L*m) true ω ω'
        (fun a ha => h a (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))))
      (not_congr (horizontal_readsOnly a (a+W) (-2*m) (L*m) false ω ω'
        (fun a ha => h a (Finset.mem_union_right _ ha)))))

theorem LongTest_measurable (a W m L : ℤ) : MeasurableSet {ω | LongTest ω a W m L} :=
  finiteSupport_measurable _ (LongTest_readsOnly a W m L)

theorem ShortTest_measurable (a W m L : ℤ) : MeasurableSet {ω | ShortTest ω a W m L} :=
  finiteSupport_measurable _ (ShortTest_readsOnly a W m L)

theorem rectangleSupport_constraints {a W b t : ℤ} {z : PlaneSite×Bool}
    (h : z ∈ rectangleSupport a W b t) :
    a ≤ transverse z.1 ∧ transverse z.1 ≤ W ∧ b ≤ height z.1 ∧ height z.1 ≤ t := by
  exact (mem_rectangleSites z.1).mp (Finset.mem_product.mp h).1

/-- Both long and short supports eventually escape every fixed bond as
the strip offset a and scale m diverge. No width assumption is needed. -/
theorem testSupports_escape (a W m : ℕ → ℤ) (L : ℤ)
    (ha : Tendsto a atTop atTop) (hm : Tendsto m atTop atTop) (z : PlaneSite×Bool) :
    ∀ᶠ n in atTop, z ∉ longSupport (a n) (W n) (m n) L ∪
      shortSupport (a n) (W n) (m n) L := by
  have haa := tendsto_atTop.mp ha (|transverse z.1|+1)
  have hmm := tendsto_atTop.mp hm (|height z.1|+1)
  filter_upwards [haa,hmm] with n han hmn
  simp only [longSupport,shortSupport,Finset.mem_union,not_or]
  have hnegx := neg_le_abs (transverse z.1)
  have hposx := le_abs_self (transverse z.1)
  have hnegy := neg_le_abs (height z.1)
  have hposy := le_abs_self (height z.1)
  refine ⟨⟨⟨?_,?_⟩,?_⟩,⟨⟨?_,?_⟩,?_⟩⟩ <;> intro h
  all_goals have hb := rectangleSupport_constraints h; omega

theorem EncounterWithin.mono_time (u : Bool → PlaneSite) (goal : PlaneSite → Prop)
    {n m : ℕ} (hm : n ≤ m) (x : PlaneSite)
    (h : EncounterWithin u goal x n) : EncounterWithin u goal x m := by
  induction n generalizing m x with
  | zero =>
    cases m
    · exact h
    · exact Or.inl h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (fun i => ih (Nat.le_of_succ_le_succ hm) _ (h i))

theorem EncounterWithin.weaken (u : Bool → PlaneSite) {G H : PlaneSite → Prop}
    (hGH : ∀ x, G x → H x) (n : ℕ) (x : PlaneSite)
    (h : EncounterWithin u G x n) : EncounterWithin u H x n := by
  induction n generalizing x with
  | zero => exact hGH x h
  | succ n ih =>
    rcases h with h | h
    · exact Or.inl (hGH x h)
    · exact Or.inr (fun i => ih _ (h i))

/-- Long test throughout a fixed box, with search time 2m+H and descent
length Lm-H as in C5. All integer inequalities are in parity coordinates. -/
theorem longTest_forces (ω : BondField PlaneSite) {a W m L H : ℤ}
    (hH : 0 ≤ H) (ha : H < a) (hm : H < m) (_hL : 0 ≤ L)
    (hLM : H ≤ L*m) (h : LongTest ω a W m L)
    (x : PlaneSite) (hx : |transverse x| ≤ H) (ht : |height x| ≤ H) :
    EncounterWithin upward (fun y => HasDescent upward ω y (L*m-H).toNat)
      x (2*m+H).toNat := by
  obtain ⟨⟨P,hP,hPs⟩,⟨Q,hQ,hQs⟩,hbridge⟩ := h
  have hlo : -L*m ≤ height x := by have ht' := (abs_le.mp ht).1; nlinarith
  have hhi : height x ≤ m := (abs_le.mp ht).2.trans hm.le
  have hxP : transverse (P.pos (height x)) ≤ transverse x := by
    have h := (hPs _ hlo (by omega)).2
    have h' := (abs_le.mp hx).1
    omega
  have hxQ : transverse x ≤ transverse (Q.pos (height x)) := by
    have h := (hQs _ hlo (by omega)).1
    have h' := (abs_le.mp hx).2
    omega
  have henc := long_test_encounter P Q hP hQ
    (fun t ht ht' => by have hp := (hPs t ht ht').2; have hq := (hQs t ht ht').1; omega)
    (fun t ht ht' => (hPs t ht ht').1)
    (fun t ht ht' => (hQs t ht ht').2)
    (by nlinarith) hbridge x hlo hhi hxP hxQ (L*m-H).toNat (by
      rw [Int.toNat_of_nonneg (by omega)]
      have ht' := (abs_le.mp ht).1
      nlinarith)
  apply EncounterWithin.mono_time upward _ _ x henc
  have ht' := (abs_le.mp ht).1
  omega

/-- The alternating route stays within one transverse unit of its start. -/
def alternatingRoute (x : PlaneSite) (n : ℕ) : PlaneSite :=
  x + ((((n+1)/2:ℕ):ℤ),((n/2:ℕ):ℤ))

theorem alternatingRoute_zero (x : PlaneSite) : alternatingRoute x 0 = x := by
  rcases x with ⟨a,b⟩
  simp [alternatingRoute]

theorem alternatingRoute_steps (x : PlaneSite) (n : ℕ) :
    ∃ i, alternatingRoute x (n+1) = alternatingRoute x n+upward i := by
  have he : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases he with he | he
  · refine ⟨true,Prod.ext ?_ ?_⟩ <;> simp [alternatingRoute,upward] <;> omega
  · refine ⟨false,Prod.ext ?_ ?_⟩ <;> simp [alternatingRoute,upward] <;> omega

theorem alternatingRoute_height (x : PlaneSite) (n : ℕ) :
    height (alternatingRoute x n) = height x+n := by
  rw [route_height (alternatingRoute x) (alternatingRoute_steps x),alternatingRoute_zero]

theorem alternatingRoute_transverse (x : PlaneSite) (n : ℕ) :
    transverse x ≤ transverse (alternatingRoute x n) ∧ transverse (alternatingRoute x n) ≤ transverse x+1 := by
  unfold alternatingRoute
  rw [transverse_add]
  unfold transverse
  omega

/-- Short test excludes all descendants to the height H+2m below the
start, along the alternating route of length Lm-H. -/
theorem shortTest_route (ω : BondField PlaneSite) {a W m L H : ℤ}
    (hH : 0 ≤ H) (ha : H+1 < a) (hW : 0 ≤ W) (hm : H < m) (_hL : 0 ≤ L)
    (hLM : H ≤ L*m) (h : ShortTest ω a W m L)
    (x : PlaneSite) (hx : |transverse x| ≤ H) (ht : |height x| ≤ H) :
    ∀ n ≤ (L*m-H).toNat, ∀ y, Descendant ω (alternatingRoute x n) y →
      height y ≠ height (alternatingRoute x 0) - ((2*m+H).toNat:ℤ) := by
  intro n hn y hy
  have hn' : (n:ℤ) ≤ L*m-H := by
    have hcast : ((L*m-H).toNat:ℤ) = L*m-H := Int.toNat_of_nonneg (by omega)
    omega
  have hrouteheight := alternatingRoute_height x n
  have hrouteTrans := alternatingRoute_transverse x n
  have hrouteLow : -m ≤ height (alternatingRoute x n) := by
    have ht' := (abs_le.mp ht).1
    omega
  have hrouteHigh : height (alternatingRoute x n) ≤ L*m := by
    have ht' := (abs_le.mp ht).2
    omega
  have hrouteLeft : -a ≤ transverse (alternatingRoute x n) := by
    have hx' := (abs_le.mp hx).1
    omega
  have hrouteRight : transverse (alternatingRoute x n) ≤ a := by
    have hx' := (abs_le.mp hx).2
    omega
  have havoid := short_test_no_descent ω (by omega : -a-W ≤ -a) (by omega : -a ≤ a)
    (by omega : a ≤ a+W) (by omega : -2*m ≤ -m) h.1 h.2.1 h.2.2
    (alternatingRoute x n) hrouteLow hrouteHigh hrouteLeft hrouteRight
  have hfloor := descendant_above_floor ω (alternatingRoute x n) (-2*m) (by omega) havoid y hy
  have hneq := havoid y hy
  rw [alternatingRoute_zero]
  have hcast : ((2*m+H).toNat:ℤ) = 2*m+H := Int.toNat_of_nonneg (by omega)
  rw [hcast]
  have ht' := (abs_le.mp ht).2
  omega

end
end FiniteRange.Games.Counterexample
