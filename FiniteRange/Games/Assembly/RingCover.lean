import FiniteRange.Games.Assembly.RingTest

/-! H8. Union over a deterministic mesh of possible lattice centers.
The scale parameter L is free here, including L = log log N. -/
open MeasureTheory Filter Set Real
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def Rings (P : Finset (X →+ ℝ)) (u j N L : ℝ) (ω : Ω) :=
  ∀ y, dist y 0 ≤ 2*(N*exp (L/2)) →
    ∃ R ∈ Icc (N*exp (-L)) (N*exp (-L/2)), m.RingSuccess P u j R y ω

private theorem ring_net {j N L : ℝ} (hj : 2 ≤ j) (hN : 0 < N) (hL : 0 ≤ L) :
    2*(N*exp (L/2)) ≤ 2*(4*j*exp (2*L)*(N*exp (-L)/(4*j))) := by
  have hj' : 0 < j := by linarith
  have he : 4*j*exp (2*L)*(N*exp (-L)/(4*j)) = N*exp L := by
    rw [show 4*j*exp (2*L)*(N*exp (-L)/(4*j)) = N*(exp (2*L)*exp (-L)) by field_simp,
      ← exp_add,show 2*L+ -L = L by ring]
  rw [he]
  gcongr
  linarith

theorem ring_cover (P : Finset (X →+ ℝ)) (u : ℝ) {j N L B : ℝ}
    (hj : 2 ≤ j) (hN : 0 < N) (hL : 0 ≤ L) (hρ : m.ρ < N*exp (-L)) (hB : 0 ≤ B)
    (hpr : ∀ a : X, ∀ R ∈ Icc (N*exp (-L)) (N*exp (-L/2)),
      μ.real (m.ringBad P u j R a) ≤ exp (-(2*(B+2*d)*log (16*j)))) :
    μ.real {ω | ¬ m.Rings P u j N L ω} ≤ netConstant d*(4*j)^d * exp (-B*L) := by
  have hj' : 0 < j := by linarith
  have hlg : 0 < log (16*j) := log_pos (by linarith only [hj])
  have hmul : 1 ≤ 4*j*exp (2*L) := one_le_mul_of_one_le_of_one_le
    (by linarith only [hj]) (one_le_exp (by positivity))
  obtain ⟨F,hcard,hnet⟩ := double_net m.embed m.iso 0
    (by positivity : 0 < N*exp (-L)/(4*j)) hmul rfl
  let E := fun a => {ω | ∀ R ∈ Icc (N*exp (-L)) (N*exp (-L/2)), ω ∈ m.ringBad P u j R a}
  have hc (a : X) : μ.real (E a) ≤ exp (-(B+2*d)*L) := by
    obtain ⟨K,hK,hp⟩ := m.ring_cost_at P u hj hN hL hρ (exp_pos _).le a (hpr a)
    apply hp.trans
    rw [← exp_nat_mul,exp_le_exp]
    have hh := (div_lt_iff₀ (by positivity : 0 < 2*log (16*j))).mp hK
    linarith only [mul_le_mul_of_nonneg_left hh.le (show 0 ≤ B+2*d by positivity)]
  refine (cover_probability (E := E) F ?_ (fun a _ => hc a)).trans
    ((mul_le_mul_of_nonneg_right hcard (exp_pos _).le).trans ?_)
  · intro ω hbad
    by_contra h
    apply hbad
    intro y hy
    obtain ⟨a,ha,hya⟩ := hnet y (hy.trans (ring_net hj hN hL))
    have hn : ¬ ∀ R ∈ Icc (N*exp (-L)) (N*exp (-L/2)), ω ∈ m.ringBad P u j R a :=
      fun hh => h ⟨a,ha,hh⟩
    push Not at hn
    obtain ⟨R,hR,hh⟩ := hn
    have hpos := (mul_pos hN (exp_pos _)).trans_le hR.1
    exact ⟨R,hR,m.ring_round P u hj hpos (hya.trans
      (div_le_div_of_nonneg_right hR.1 (by positivity))) hh⟩
  · rw [mul_pow,← exp_nat_mul,← mul_assoc,mul_assoc _ (exp _),← exp_add,
      show (d:ℝ)*(2*L)+ -(B+2*d)*L = -B*L by ring]

end
end FiniteRange.Games.TranslateModel
