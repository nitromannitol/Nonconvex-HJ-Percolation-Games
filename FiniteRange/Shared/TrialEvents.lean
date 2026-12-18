import FiniteRange.Games.Tests
import FiniteRange.Shared.LiftEndpoint

/-! The two oriented crossing tests give deterministic estimates on every
start in the parity box, with error 4/l for both evaluations. -/
open Filter MeasureTheory
open scoped ENNReal
namespace FiniteRange.Games.Counterexample

variable {l n H m : ℕ} {a W : ℤ} {ω : BondField PlaneSite} {z : PlaneSite}

theorem errors_on_tests (hl : 2 < l) (hH : H < m) (hn : 0 < n)
    (ht : l*(2*m+H) ≤ 3*n) (hb : (l-1)*n ≤ l^2*m-H) (hnb : n ≤ l^2*m-H)
    (ha : (H:ℤ)+1 < a) (hW : 0 ≤ W) (hx : |transverse z| ≤ H) (hz : |height z| ≤ H)
    (rule : Rule) (e : Bool) :
    (LongTest ω a W m (↑(l^2 : ℕ)) →
      |evaluate (game upward ω) rule n z e - 1| ≤ 4/(l:ℝ)) ∧
    (ShortTest ω a W m (↑(l^2 : ℕ)) →
      |evaluate (game upward ω) rule n z e - 1/2| ≤ 4/(l:ℝ)) := by
  have hm : (H:ℤ) < m := by exact_mod_cast hH
  have hLM : (H:ℤ) ≤ (↑(l^2 : ℕ) : ℤ)*m := by
    exact_mod_cast (show H ≤ l^2*m by omega)
  have hb' : ((↑(l^2 : ℕ) : ℤ)*m - H).toNat = l^2*m-H := by omega
  have ht' : ((2:ℤ)*m+H).toNat = 2*m+H := by omega
  constructor
  · intro h
    have hh := longTest_forces ω (Int.natCast_nonneg H) (by omega : (H:ℤ) < a)
      hm (by positivity) hLM h z hx hz
    rw [hb',ht'] at hh
    exact long_error hl hn ht hb hnb hh rule e
  intro h
  have hh := shortTest_route ω (Int.natCast_nonneg H) ha hW hm (by positivity) hLM h z hx hz
  rw [hb',ht'] at hh
  have hu := route_total_upper ω _ _ (alternatingRoute_steps z) _ hh rule n hnb
  have hd := route_discount_upper ω _ _ (alternatingRoute_steps z) _ hh rule
    (by positivity : 0 < 1/(n:ℝ)) (rate_le_one hn)
  rw [alternatingRoute_zero] at hu hd
  exact short_error hl hn ht hb rule hu hd e

def ScaleTests (p : unitInterval) (l : ℕ) :=
  ∃ (a W : ℕ → ℤ) (u v : ℝ≥0∞), Tendsto a atTop atTop ∧
    u ≠ 0 ∧ v ≠ 0 ∧ ∀ᶠ n in atTop, 0 ≤ W n ∧
    u ≤ bondLaw PlaneSite p {ω | LongTest ω (a n) (W n) (evenScale l n) (↑(l^2 : ℕ))} ∧
    v ≤ bondLaw PlaneSite p {ω | ShortTest ω (a n) (W n) (evenScale l n) (↑(l^2 : ℕ))}

theorem from_scale_tests (p : unitInterval) (d : ℕ) (ν : ℕ → ℕ) (hν : Tendsto ν atTop atTop)
    (h : ∀ l : ℕ, 2 < l → ScaleTests p l) :
    ∀ᵐ ω ∂bondLaw (Site (d+2)) p,
      CommonLimit (game (planeJump d) ω) ν 1 ∧
      CommonLimit (game (planeJump d) ω) ν (1/2) := by
  have hh (k : ℕ) :
      ∃ (s : ℕ → Finset (PlaneSite × Bool)) (F G : ℕ → Set (BondField PlaneSite))
        (u v : ℝ≥0∞), u ≠ 0 ∧ v ≠ 0 ∧ (∀ z, ∀ᶠ n in atTop, z ∉ s n) ∧
        ∀ᶠ n in atTop, ReadsOnly (F n) (s n) ∧ ReadsOnly (G n) (s n) ∧
        u ≤ bondLaw PlaneSite p (F n) ∧ v ≤ bondLaw PlaneSite p (G n) ∧
        ∀ ω z, |transverse z| ≤ k → |height z| ≤ k → ∀ rule e,
          (ω ∈ F n → |evaluate (game upward ω) rule n z e - 1| ≤ errorRate k) ∧
          (ω ∈ G n → |evaluate (game upward ω) rule n z e - 1/2| ≤ errorRate k) := by
    let l := k+3
    have hl : 2 < l := by unfold l; omega
    let m := fun n => (evenScale l n : ℤ)
    let L : ℤ := ↑(l^2 : ℕ)
    obtain ⟨a,W,u,v,ha,hu,hv,ht⟩ := h l hl
    have hm : Tendsto m atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (evenScale_tendsto (by omega : 0 < l))
    refine ⟨fun n => longSupport (a n) (W n) (m n) L ∪ shortSupport (a n) (W n) (m n) L,
      fun n => {ω | LongTest ω (a n) (W n) (m n) L},
      fun n => {ω | ShortTest ω (a n) (W n) (m n) L},
      u,v,hu,hv,testSupports_escape a W m L ha hm,?_⟩
    filter_upwards [ht,ha.eventually (eventually_gt_atTop ((k:ℤ)+1)),evenScale_trials hl k]
      with n hn han hs
    refine ⟨?_,?_,hn.2.1,hn.2.2,?_⟩
    · exact fun ω ω' he => LongTest_readsOnly _ _ _ _ ω ω'
        (fun i hi => he i (Finset.mem_union_left _ hi))
    · exact fun ω ω' he => ShortTest_readsOnly _ _ _ _ ω ω'
        (fun i hi => he i (Finset.mem_union_right _ hi))
    intro ω z hx hz rule e
    exact errors_on_tests hl hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 han hn.1 hx hz rule e
  choose s F G u v hu hv hs ht using hh
  apply Filter.Eventually.and
  · apply lift_endpoint p d ν hν
    intro k
    refine ⟨s k,F k,u k,hu k,hs k,?_⟩
    filter_upwards [ht k] with n hn
    exact ⟨hn.1,hn.2.2.1,fun ω hω z hx hz rule e => (hn.2.2.2.2 ω z hx hz rule e).1 hω⟩
  apply lift_endpoint p d ν hν
  intro k
  refine ⟨s k,G k,v k,hv k,hs k,?_⟩
  filter_upwards [ht k] with n hn
  exact ⟨hn.2.1,hn.2.2.2.1,fun ω hω z hx hz rule e => (hn.2.2.2.2 ω z hx hz rule e).2 hω⟩

end FiniteRange.Games.Counterexample
