import FiniteRange.Games.Route
import FiniteRange.Games.Pathwise

/-! C2. A single positional column confines all prefixes of every
opposing sequence of rows to the concrete route descendant region. -/
namespace FiniteRange.Games.Counterexample
noncomputable section

theorem route_positional_column (ω : PlaneSite→Bool→Bool) (route : ℕ→PlaneSite)
    (N : ℕ) (hroute : ∀ t, ∃ i, route (t+1)=route t+upward i)
    (a : ℕ) (havoid : ∀ t≤N, ∀ x, Descendant ω (route t) x →
      height x≠height (route 0)-(a:ℤ)) :
    ∃ col : PlaneSite→Column, ∀ w : List Row, w.length≤N →
      RouteRegion ω route N (pathWithColumn upward ω col (route 0) w).1 ∧
      2*(pathWithColumn upward ω col (route 0) w).2 =
        w.length+heightHom (route 0)-heightHom (pathWithColumn upward ω col (route 0) w).1 ∧
      (pathWithColumn upward ω col (route 0) w).2≤(w.length+a)/2 := by
  let B := RouteRegion ω route N
  let A : ℝ := a-heightHom (route 0)
  let cap : ℝ := heightHom (route 0)+N
  have hbelow : ∀ x, B x → -A≤heightHom x := by
    intro x hx
    have h := routeRegion_above_floor ω route N hroute (height (route 0)-(a:ℤ))
      (by omega) havoid x hx
    change -((a:ℝ)-(height (route 0):ℝ))≤(height x:ℝ)
    exact_mod_cast (show -( (a:ℤ)-height (route 0))≤height x by omega)
  have hsearch : ∀ x, B x → heightHom x<cap → ∃ i, B (x+upward i) := by
    intro x hx hcap
    apply routeRegion_upward ω route N hroute x hx
    change (height x:ℝ)<(height (route 0):ℝ)+(N:ℝ) at hcap
    exact_mod_cast hcap
  obtain ⟨col,hcol⟩ := safe_path_identity upward ω heightHom heightHom_upward B A cap hbelow
    (routeRegion_downward ω route N) hsearch
  refine ⟨col,fun w hw => ?_⟩
  have hcap : heightHom (route 0)+w.length≤cap := by
    dsimp [cap]
    linarith [show (w.length:ℝ)≤N by exact_mod_cast hw]
  obtain ⟨hb,hi,hu⟩ := hcol (route 0) w ⟨0,Nat.zero_le _,Descendant.root_mem⟩ hcap
  exact ⟨hb,hi,by dsimp [A] at hu; linarith only [hu]⟩

end
end FiniteRange.Games.Counterexample
