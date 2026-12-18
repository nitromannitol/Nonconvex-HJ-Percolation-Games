import FiniteRange.Games.Percolation

/-! ## C2: construction of the confined descendant region from a search route -/

namespace FiniteRange.Games.Counterexample

noncomputable section

/-- The open descendants of a site, including that site itself. -/
inductive Descendant (ω : PlaneSite → Bool → Bool) (root : PlaneSite) : PlaneSite → Prop
  | root_mem : Descendant ω root root
  | down {x : PlaneSite} (h : Descendant ω root x) (i : Bool)
      (hi : ω x i = true) : Descendant ω root (x-upward i)

def heightHom : PlaneSite →+ ℝ where
  toFun z := height z
  map_zero' := by norm_num [height]
  map_add' z w := by rw [height_add, Int.cast_add]

theorem heightHom_upward (i : Bool) : heightHom (upward i) = 1 := by
  change ((height (upward i):ℤ):ℝ) = 1
  rw [height_upward]
  norm_num

theorem height_downward (z : PlaneSite) (i : Bool) :
    height (z-upward i) = height z-1 := by
  cases i <;> rcases z with ⟨a,b⟩ <;> simp [height, upward] <;> omega

/-- The union of the open descendants of the first N+1 route vertices. -/
def RouteRegion (ω : PlaneSite → Bool → Bool) (route : ℕ → PlaneSite) (N : ℕ)
    (x : PlaneSite) : Prop :=
  ∃ t ≤ N, Descendant ω (route t) x

theorem routeRegion_downward (ω : PlaneSite → Bool → Bool) (route : ℕ → PlaneSite)
    (N : ℕ) (x : PlaneSite) (i : Bool) (hx : RouteRegion ω route N x) (hi : ω x i = true) :
    RouteRegion ω route N (x-upward i) := by
  obtain ⟨t,ht,hdesc⟩ := hx
  exact ⟨t,ht,.down hdesc i hi⟩

theorem route_height (route : ℕ → PlaneSite)
    (hroute : ∀ t, ∃ i, route (t+1) = route t+upward i) (t : ℕ) :
    height (route t) = height (route 0)+(t:ℤ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨i,hi⟩ := hroute t
    rw [hi, height_add, height_upward, ih]
    omega

/-- At a descendant below the top route height, an available upward step
stays in the descendant region: reverse the last downward step or take
the next route step. -/
theorem routeRegion_upward (ω : PlaneSite → Bool → Bool) (route : ℕ → PlaneSite)
    (N : ℕ) (hroute : ∀ t, ∃ i, route (t+1) = route t+upward i)
    (x : PlaneSite) (hx : RouteRegion ω route N x)
    (hheight : height x < height (route 0)+(N:ℤ)) :
    ∃ i, RouteRegion ω route N (x+upward i) := by
  obtain ⟨t,ht,hdesc⟩ := hx
  cases hdesc with
  | root_mem =>
    rw [route_height route hroute t] at hheight
    have ht' : t < N := by omega
    obtain ⟨i,hi⟩ := hroute t
    refine ⟨i,t+1,Nat.succ_le_of_lt ht',?_⟩
    rw [← hi]
    exact Descendant.root_mem
  | down h i hi =>
    refine ⟨i,t,ht,?_⟩
    rw [sub_add_cancel]
    exact h

/-- If the root starts above a forbidden height and no open descendant is
at that height, every descendant stays above it. Downward steps change
height by exactly one. -/
theorem descendant_above_floor (ω : PlaneSite → Bool → Bool) (root : PlaneSite) (floor : ℤ)
    (hroot : floor ≤ height root)
    (havoid : ∀ x, Descendant ω root x → height x ≠ floor)
    (x : PlaneSite) (hx : Descendant ω root x) :
    floor ≤ height x := by
  induction hx with
  | root_mem => exact hroot
  | @down z hz i hi ih =>
    have ht := havoid z hz
    rw [height_downward]
    omega

theorem routeRegion_above_floor (ω : PlaneSite → Bool → Bool) (route : ℕ → PlaneSite)
    (N : ℕ) (hroute : ∀ t, ∃ i, route (t+1) = route t+upward i)
    (floor : ℤ) (hroot : floor ≤ height (route 0))
    (havoid : ∀ t ≤ N, ∀ x, Descendant ω (route t) x → height x ≠ floor)
    (x : PlaneSite) (hx : RouteRegion ω route N x) :
    floor ≤ height x := by
  obtain ⟨t,ht,hdesc⟩ := hx
  apply descendant_above_floor ω (route t) floor _ (havoid t ht) x hdesc
  rw [route_height route hroute t]
  omega

/-- The finite-horizon upper bound of C2 from the actual geometric
descendant exclusion hypothesis, at the origin of the route. -/
theorem route_total_upper (ω : PlaneSite → Bool → Bool) (route : ℕ → PlaneSite)
    (N : ℕ) (hroute : ∀ t, ∃ i, route (t+1) = route t+upward i)
    (a : ℕ) (havoid : ∀ t ≤ N, ∀ x, Descendant ω (route t) x →
      height x ≠ height (route 0) - (a:ℤ))
    (rule : Rule) (n : ℕ) (hn : n ≤ N) :
    (game upward ω).total rule n (route 0) ≤ ((n:ℝ)+a)/2 := by
  let B := RouteRegion ω route N
  let A : ℝ := a-heightHom (route 0)
  let cap : ℝ := heightHom (route 0)+N
  have hbelow : ∀ x, B x → -A ≤ heightHom x := by
    intro x hx
    have h := routeRegion_above_floor ω route N hroute (height (route 0)-(a:ℤ))
      (by omega) havoid x hx
    change -((a:ℝ)-(height (route 0):ℝ)) ≤ (height x:ℝ)
    exact_mod_cast (show -( (a:ℤ)-height (route 0)) ≤ height x by omega)
  have hsearch : ∀ x, B x → heightHom x < cap → ∃ i, B (x+upward i) := by
    intro x hx hcap
    apply routeRegion_upward ω route N hroute x hx
    change (height x:ℝ) < (height (route 0):ℝ)+(N:ℝ) at hcap
    exact_mod_cast hcap
  have ht := confined_total_upper upward ω heightHom heightHom_upward B A cap hbelow
    (routeRegion_downward ω route N) hsearch rule n (route 0)
    ⟨0,Nat.zero_le _,Descendant.root_mem⟩ (by dsimp [cap]; exact add_le_add_right (by exact_mod_cast hn) _)
  dsimp [A] at ht
  linarith

/-- The geometric discounted upper bound, with the tail after N turns. -/
theorem route_discount_upper (ω : PlaneSite → Bool → Bool) (route : ℕ → PlaneSite)
    (N : ℕ) (hroute : ∀ t, ∃ i, route (t+1) = route t+upward i)
    (a : ℕ) (havoid : ∀ t ≤ N, ∀ x, Descendant ω (route t) x →
      height x ≠ height (route 0) - (a:ℤ))
    (rule : Rule) {rate : ℝ} (hr : 0 < rate) (hr' : rate ≤ 1) :
    (game upward ω).discountValue rule rate (route 0) ≤
      1/2 + rate*(a:ℝ)/2 + (1-rate)^N/2 := by
  let B := RouteRegion ω route N
  let A : ℝ := a-heightHom (route 0)
  let cap : ℝ := heightHom (route 0)+N
  have hbelow : ∀ x, B x → -A ≤ heightHom x := by
    intro x hx
    have h := routeRegion_above_floor ω route N hroute (height (route 0)-(a:ℤ))
      (by omega) havoid x hx
    change -((a:ℝ)-(height (route 0):ℝ)) ≤ (height x:ℝ)
    exact_mod_cast (show -((a:ℤ)-height (route 0)) ≤ height x by omega)
  have hsearch : ∀ x, B x → heightHom x < cap → ∃ i, B (x+upward i) := by
    intro x hx hcap
    apply routeRegion_upward ω route N hroute x hx
    change (height x:ℝ) < (height (route 0):ℝ)+(N:ℝ) at hcap
    exact_mod_cast hcap
  have ht := confined_discount_upper upward ω heightHom heightHom_upward B A cap hbelow
    (routeRegion_downward ω route N) hsearch rule hr hr' N (route 0)
    ⟨0,Nat.zero_le _,Descendant.root_mem⟩ (by dsimp [cap]; rfl)
  dsimp [A] at ht
  nlinarith

end
end FiniteRange.Games.Counterexample
