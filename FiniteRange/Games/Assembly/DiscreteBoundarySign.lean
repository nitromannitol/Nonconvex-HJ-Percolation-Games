import FiniteRange.Games.Assembly.DiscreteBarrier
import FiniteRange.Shared.LastPoint

/-! H9: radial rounding, the deterministic contradiction at the origin,
and the resulting sign dichotomy on the strictly convex frontier. -/
open Set Filter Metric Topology FiniteRange.Shared
open scoped RealInnerProductSpace
namespace FiniteRange.Games
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rounding the radial test at distance s by at most B gives the stated
slope-radius bound. E₀ allows the additive height error in H11. -/
theorem radial_hull_cap {q z : E} {s A C B E₀ W : ℝ}
    (hs : 0 < s) (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : 0 ≤ B) (hE : 0 ≤ E₀)
    (hq : ‖q‖ ≤ A) (hround : ‖z-(s/‖q‖) • q‖ ≤ B)
    (hhull : ⟪q,z⟫ ≤ W) (hW : W ≤ C*(‖z‖+E₀)) :
    ‖q‖ ≤ C+((A+C)*B+C*E₀)/s := by
  by_cases hq0 : q=0
  · subst q
    simp only [norm_zero]
    positivity
  have hq' : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  let v := (s/‖q‖) • q
  have hv : ‖v‖ = s := by
    dsimp [v]
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hq'.ne']
  have hinner : ⟪q,v⟫ = s*‖q‖ := by
    dsimp [v]
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  have he := (real_inner_le_norm q (v-z)).trans
    (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
  rw [inner_sub_right,hinner,norm_sub_rev v z] at he
  have htri := norm_add_le (z-v) v
  rw [sub_add_cancel,hv] at htri
  have hr : ‖z-v‖ ≤ B := hround
  have hW' : W ≤ C*(s+B+E₀) := hW.trans
    (mul_le_mul_of_nonneg_left (by linarith) hC)
  have hinner' := he.trans (mul_le_mul_of_nonneg_left hr hA)
  have h := (le_div_iff₀ hs).mpr (show (‖q‖-C)*s ≤ (A+C)*B+C*E₀ by nlinarith)
  linarith

namespace Game
variable {X I J : Type*} [PseudoMetricSpace X]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

omit [PseudoMetricSpace X] in
/-- A bounded-above affine drift from the support induction forces the
entire asymptotic lower average. Hence the unit of low probability
information needed by H9 is just arbitrarily late values below u<k. -/
theorem support_barrier_excludes_low (G : Game X I J) (rule : Rule)
    (ell F : X → ℝ) (x : X) {u k : ℝ} (huk : u < k)
    (hbarrier : ∀ n : ℕ, (G.S rule)^[n] ell x+k*n ≤ F x)
    (hlo : ∃ᶠ n : ℕ in atTop, (G.tilt ell).average rule n x < u) : False := by
  have hη : 0 < k-u := sub_pos.mpr huk
  have hlarge : ∀ᶠ n : ℕ in atTop, (F x-ell x)/(k-u)+1 < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨n,⟨hn,hbig⟩,hpos⟩ := ((hlo.and_eventually hlarge).and_eventually
    (eventually_gt_atTop (0:ℕ))).exists
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hpos
  have hb := hbarrier n
  rw [G.dual_iterate_affine] at hb
  unfold average at hn
  have hlo' := (div_lt_iff₀ hn').mp hn
  have hbig' : F x-ell x < (k-u)*(n:ℝ) := by
    have hh := (div_lt_iff₀ hη).mp (show (F x-ell x)/(k-u) < (n:ℝ) by linarith)
    simpa [mul_comm] using hh
  linarith

/-- H11 radial contact gives a proportional ball of high values directly.
When applied to the reflected game this furnishes the low-ball implication
for the original game. No ordered spatial comparison is used here. -/
theorem radial_contact_ball_lower (G : Game X I J) (rule : Rule)
    (ell W : X → ℝ) {D c : ℝ} (hmove : ∀ x i j, dist (G.next x i j) x ≤ D)
    (hW : ∀ x, 0 ≤ W x) {t : ℕ} (ht : 0 < t) (x : X)
    (hcontact : (G.S rule)^[t] (fun y => ell y+W y) x ≤ ell x+W x-c*t) :
    c-W x/(t:ℝ) ≤ (G.tilt ell).average rule t x := by
  have hh := G.S_iterate_local_le rule hmove (f := ell) (g := fun y => ell y+W y) t x
    (fun y _ => by linarith [hW y])
  rw [G.dual_iterate_affine] at hh
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  unfold average
  apply (le_div_iff₀ ht').mpr
  rw [sub_mul,div_mul_cancel₀ _ ht'.ne']
  linarith

end Game

/-- The deterministic conclusion of H9 once the random sample has been
selected. The relative low set is disjoint from the terminal frontier,
and radial or escape comparison puts every remaining low slope in the
cap. If the upper frontier sign held, the selected contact and support
barrier would contradict the late low test. -/
theorem discrete_boundary_sign {X I J Ω : Type*} [PseudoMetricSpace X]
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (G : Ω → Game X I J) (rule : Rule) (pos : X → E) (x₀ : X)
    (U V : E → ℝ) (p : E) {a b C : ℝ} (hab : a < b) (hV : Continuous V)
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) (hi : (0:E) ∈ interior K)
    (hrank : 1 < Module.rank ℝ E)
    (hterminal : Disjoint {q : E | ‖q‖ ≤ C ∧ (V (p+q)=a ∨ U (p+q)<b)} (frontier K))
    (hcap : ∀ q ∈ K, V (p+q)=a ∨ U (p+q)<b → ‖q‖ ≤ C)
    (hsample : ∀ u k₁ k₂, a < u → u < k₁ → k₁ < k₂ → k₂ < b →
      (∀ q ∈ frontier K, k₂ < V (p+q)) →
      ∃ (ω : Ω) (center : E) (F : X → ℝ), let ell := fun x => ⟪p,pos x-center⟫
        (∀ n : ℕ, ((G ω).S rule)^[n] ell x₀+k₁*n ≤ F x₀) ∧
        ∃ᶠ n : ℕ in atTop, ((G ω).tilt ell).average rule n x₀ < u) :
    ∀ q ∈ frontier K, V (p+q)<a ∧ b ≤ U (p+q) := by
  have hf (q) (hq : q ∈ frontier K) : V (p+q) ≠ a ∧ b ≤ U (p+q) := by
    have hqK := hK.isClosed.frontier_subset hq
    have hdis : q ∉ {q : E | ‖q‖ ≤ C ∧ (V (p+q)=a ∨ U (p+q)<b)} :=
      fun hqL => Set.disjoint_left.mp hterminal hqL hq
    exact ⟨fun he => hdis ⟨hcap q hqK (Or.inl he),Or.inl he⟩,
      le_of_not_gt fun hu => hdis ⟨hcap q hqK (Or.inr hu),Or.inr hu⟩⟩
  have hconn := frontier_connected hrank hK hconv hi
  have hv : Continuous (fun q => V (p+q)) := hV.comp (continuous_const.add continuous_id)
  rcases continuous_sign hv hconn.isPreconnected (fun q hq => (hf q hq).1) with hlt | hgt
  · exact fun q hq => ⟨hlt q hq,(hf q hq).2⟩
  have hfr : IsCompact (frontier K) := hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset
  obtain ⟨q,hq,hmin⟩ := hfr.exists_isMinOn hconn.nonempty hv.continuousOn
  obtain ⟨k₂,hk₂,hbound⟩ := exists_between (lt_min hab (hgt q hq))
  obtain ⟨k₁,hk₁,hlt₂⟩ := exists_between hk₂
  obtain ⟨u,hu,hlt₁⟩ := exists_between hk₁
  obtain ⟨ω,center,F,hb,hl⟩ := hsample u k₁ k₂ hu hlt₁ hlt₂ (lt_min_iff.mp hbound).1
    (fun z hz => (lt_min_iff.mp hbound).2.trans_le (hmin hz))
  exact ((G ω).support_barrier_excludes_low rule (fun x => ⟪p,pos x-center⟫) F x₀ hlt₁ hb hl).elim

end
end FiniteRange.Games
