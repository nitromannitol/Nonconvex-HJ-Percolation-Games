import FiniteRange.Games.CounterStrategies

/-! ## C3–C4: deterministic geometry on the parity lattice

A site has coordinates in the two upward basis directions. In the parity
representation the height is their sum and the transverse coordinate their
difference, giving exactly the lattice x+t even. Paths are parametrized
by integer height.
-/

namespace FiniteRange.Games.Counterexample

noncomputable section

abbrev PlaneSite := ℤ × ℤ

def upward : Bool → PlaneSite
  | true => (1,0)
  | false => (0,1)

def height (z : PlaneSite) : ℤ := z.1+z.2
def transverse (z : PlaneSite) : ℤ := z.1-z.2

theorem height_upward (i : Bool) : height (upward i) = 1 := by cases i <;> rfl

theorem transverse_upward (i : Bool) :
    transverse (upward i) = if i then 1 else -1 := by cases i <;> rfl

theorem height_add (z w : PlaneSite) : height (z+w) = height z + height w := by
  rcases z with ⟨a,b⟩
  rcases w with ⟨c,d⟩
  simp [height]
  ring

theorem transverse_add (z w : PlaneSite) : transverse (z+w) = transverse z+transverse w := by
  rcases z with ⟨a,b⟩
  rcases w with ⟨c,d⟩
  simp [transverse]
  ring

theorem parity (z : PlaneSite) : Even (height z + transverse z) := by
  refine ⟨z.1, ?_⟩
  unfold height transverse
  omega

theorem same_height_transverse_injective {z w : PlaneSite}
    (h : height z = height w) (ht : transverse z = transverse w) : z = w := by
  apply Prod.ext
  · unfold height transverse at *
    omega
  · unfold height transverse at *
    omega

/-- A sequence of nearest-neighbor upward steps, parametrized by height.
All geometry outside the given integer interval is immaterial. -/
structure UpPath (lo hi : ℤ) where
  pos : ℤ → PlaneSite
  height_eq : ∀ t, lo ≤ t → t ≤ hi → height (pos t) = t
  step : ∀ t, lo ≤ t → t < hi → ∃ i, pos (t+1) = pos t + upward i

def UpPath.IsOpen {lo hi : ℤ} (P : UpPath lo hi) (ω : PlaneSite → Bool → Bool) : Prop :=
  ∀ t, lo ≤ t → t < hi → ∃ i, P.pos (t+1) = P.pos t + upward i ∧ ω (P.pos (t+1)) i = true

def UpPath.InStrip {lo hi : ℤ} (P : UpPath lo hi) (left right : ℤ) : Prop :=
  ∀ t, lo ≤ t → t ≤ hi → left ≤ transverse (P.pos t) ∧ transverse (P.pos t) ≤ right

def UpPath.restrict {lo hi lo' hi' : ℤ} (P : UpPath lo hi)
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi) : UpPath lo' hi' where
  pos := P.pos
  height_eq t ht ht' := P.height_eq t (hlo.trans ht) (ht'.trans hhi)
  step t ht ht' := P.step t (hlo.trans ht) (ht'.trans_le hhi)

theorem UpPath.restrict_open {lo hi lo' hi' : ℤ} {P : UpPath lo hi}
    {ω : PlaneSite → Bool → Bool} (hP : P.IsOpen ω) (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    (P.restrict hlo hhi).IsOpen ω :=
  fun t ht ht' => hP t (hlo.trans ht) (ht'.trans_le hhi)

theorem UpPath.transverse_step {lo hi : ℤ} (P : UpPath lo hi) (t : ℤ)
    (ht : lo ≤ t) (ht' : t < hi) :
    transverse (P.pos (t+1)) - transverse (P.pos t) = 1 ∨
      transverse (P.pos (t+1)) - transverse (P.pos t) = -1 := by
  obtain ⟨i, h⟩ := P.step t ht ht'
  rw [h, transverse_add, transverse_upward]
  cases i <;> simp <;> omega

/-- An even integer difference that changes by at most two each step
cannot switch its sign without vanishing. -/
private theorem even_integer_intermediate_nat (f : ℤ → ℤ) (n : ℕ) (lo : ℤ)
    (heven : ∀ t, lo ≤ t → t ≤ lo+n → Even (f t))
    (hstep : ∀ t, lo ≤ t → t < lo+n → f (t+1)-f t ≤ 2)
    (h₁ : f lo ≤ 0) (h₂ : 0 ≤ f (lo+n)) :
    ∃ t, lo ≤ t ∧ t ≤ lo+n ∧ f t = 0 := by
  induction n generalizing lo with
  | zero =>
    refine ⟨lo, le_rfl, by simp, ?_⟩
    simp at h₂
    omega
  | succ n ih =>
    by_cases hz : f lo = 0
    · exact ⟨lo, le_rfl, by omega, hz⟩
    · have hlo' : f lo ≤ -2 := by
        obtain ⟨k,hk⟩ := heven lo le_rfl (by omega)
        omega
      have hnext : f (lo+1) ≤ 0 := by
        have hs := hstep lo le_rfl (by omega)
        omega
      have heven' : ∀ t, lo+1 ≤ t → t ≤ (lo+1)+(n:ℤ) → Even (f t) :=
        fun t ht ht' => heven t (by omega) (by omega)
      have hstep' : ∀ t, lo+1 ≤ t → t < (lo+1)+(n:ℤ) → f (t+1)-f t ≤ 2 :=
        fun t ht ht' => hstep t (by omega) (by omega)
      obtain ⟨t, ht, ht', ht0⟩ := ih (lo+1) heven' hstep' hnext
        (by rw [show lo+1+(n:ℤ) = lo+((n+1:ℕ):ℤ) by omega]; exact h₂)
      exact ⟨t, by omega, by omega, ht0⟩

theorem even_integer_intermediate (f : ℤ → ℤ) (lo hi : ℤ) (hlo : lo ≤ hi)
    (heven : ∀ t, lo ≤ t → t ≤ hi → Even (f t))
    (hstep : ∀ t, lo ≤ t → t < hi → f (t+1)-f t ≤ 2)
    (h₁ : f lo ≤ 0) (h₂ : 0 ≤ f hi) :
    ∃ t, lo ≤ t ∧ t ≤ hi ∧ f t = 0 := by
  have hhi : hi = lo+((hi-lo).toNat : ℤ) := by omega
  have h := even_integer_intermediate_nat f (hi-lo).toNat lo
  rw [← hhi] at h
  exact h heven hstep h₁ h₂

/-- Two paths that are oppositely ordered at the endpoints of a common
height interval intersect at a lattice vertex in that interval. -/
theorem paths_meet {lo₁ hi₁ lo₂ hi₂ lo hi : ℤ}
    (P : UpPath lo₁ hi₁) (Q : UpPath lo₂ hi₂)
    (hlo₁ : lo₁ ≤ lo) (hlo₂ : lo₂ ≤ lo) (hhi₁ : hi ≤ hi₁) (hhi₂ : hi ≤ hi₂)
    (hlohi : lo ≤ hi)
    (h₁ : transverse (P.pos lo) ≤ transverse (Q.pos lo))
    (h₂ : transverse (Q.pos hi) ≤ transverse (P.pos hi)) :
    ∃ t, lo ≤ t ∧ t ≤ hi ∧ P.pos t = Q.pos t := by
  let f := fun t => transverse (P.pos t) - transverse (Q.pos t)
  have hev : ∀ t, lo ≤ t → t ≤ hi → Even (f t) := by
    intro t ht ht'
    obtain ⟨a, ha⟩ := parity (P.pos t)
    obtain ⟨b, hb⟩ := parity (Q.pos t)
    rw [P.height_eq t (hlo₁.trans ht) (ht'.trans hhi₁)] at ha
    rw [Q.height_eq t (hlo₂.trans ht) (ht'.trans hhi₂)] at hb
    exact ⟨a-b, by dsimp [f]; omega⟩
  have hs : ∀ t, lo ≤ t → t < hi → f (t+1)-f t ≤ 2 := by
    intro t ht ht'
    have hP := P.transverse_step t (hlo₁.trans ht) (ht'.trans_le hhi₁)
    have hQ := Q.transverse_step t (hlo₂.trans ht) (ht'.trans_le hhi₂)
    dsimp [f]
    omega
  obtain ⟨t, ht, ht', heq⟩ := even_integer_intermediate f lo hi hlohi hev hs
    (sub_nonpos.mpr h₁) (sub_nonneg.mpr h₂)
  refine ⟨t, ht, ht', same_height_transverse_injective ?_ (sub_eq_zero.mp heq)⟩
  rw [P.height_eq t (hlo₁.trans ht) (ht'.trans hhi₁),
    Q.height_eq t (hlo₂.trans ht) (ht'.trans hhi₂)]

/-- Concatenate at an intersection, switching from P to Q at height t. -/
def UpPath.splice {lo₁ hi₁ lo₂ hi₂ : ℤ}
    (P : UpPath lo₁ hi₁) (Q : UpPath lo₂ hi₂) (t : ℤ)
    (ht₁ : lo₁ ≤ t) (ht₁' : t ≤ hi₁) (ht₂ : lo₂ ≤ t) (ht₂' : t ≤ hi₂)
    (hmeet : P.pos t = Q.pos t) : UpPath lo₁ hi₂ where
  pos s := if s ≤ t then P.pos s else Q.pos s
  height_eq s hs hs' := by
    split
    · exact P.height_eq s hs (by omega)
    · exact Q.height_eq s (by omega) hs'
  step s hs hs' := by
    by_cases h : s < t
    · simp only [if_pos (show s ≤ t by omega), if_pos (show s+1 ≤ t by omega)]
      exact P.step s hs (by omega)
    · have hs₁ : t ≤ s := by omega
      have he : (if s ≤ t then P.pos s else Q.pos s) = Q.pos s := by
        by_cases h' : s = t
        · subst s
          simp [hmeet]
        · rw [if_neg (by omega)]
      rw [he, if_neg (show ¬ s+1 ≤ t by omega)]
      exact Q.step s (ht₂.trans hs₁) hs'

theorem UpPath.splice_open {lo₁ hi₁ lo₂ hi₂ : ℤ}
    {P : UpPath lo₁ hi₁} {Q : UpPath lo₂ hi₂} {ω : PlaneSite → Bool → Bool}
    (hP : P.IsOpen ω) (hQ : Q.IsOpen ω) (t : ℤ)
    (ht₁ : lo₁ ≤ t) (ht₁' : t ≤ hi₁) (ht₂ : lo₂ ≤ t) (ht₂' : t ≤ hi₂)
    (hmeet : P.pos t = Q.pos t) :
    (P.splice Q t ht₁ ht₁' ht₂ ht₂' hmeet).IsOpen ω := by
  intro s hs hs'
  change ∃ i, (if s+1 ≤ t then P.pos (s+1) else Q.pos (s+1)) =
    (if s ≤ t then P.pos s else Q.pos s) + upward i ∧
    ω (if s+1 ≤ t then P.pos (s+1) else Q.pos (s+1)) i = true
  by_cases h : s < t
  · simp only [if_pos (show s ≤ t by omega), if_pos (show s+1 ≤ t by omega)]
    exact hP s hs (by omega)
  · have he : (if s ≤ t then P.pos s else Q.pos s) = Q.pos s := by
      by_cases h' : s = t
      · subst s
        simp [hmeet]
      · rw [if_neg (by omega)]
    rw [he, if_neg (show ¬ s+1 ≤ t by omega)]
    exact hQ s (by omega) hs'

/-- Reversing an upward open path gives an available descent at each
vertex, of length equal to the height above its start. -/
theorem UpPath.descent {lo hi : ℤ} (P : UpPath lo hi)
    {ω : PlaneSite → Bool → Bool} (hP : P.IsOpen ω)
    (n : ℕ) (hn : lo+n ≤ hi) :
    HasDescent upward ω (P.pos (lo+n)) n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have ht : lo ≤ lo+(n:ℤ) := by omega
    have ht' : lo+(n:ℤ) < hi := by omega
    obtain ⟨i, hstep, hopen⟩ := hP (lo+n) ht ht'
    have hcast : lo+((n+1:ℕ):ℤ) = (lo+(n:ℤ))+1 := by omega
    rw [hcast]
    refine ⟨i, hopen, ?_⟩
    rw [hstep, add_sub_cancel_right]
    exact ih (by omega)

end
end FiniteRange.Games.Counterexample
