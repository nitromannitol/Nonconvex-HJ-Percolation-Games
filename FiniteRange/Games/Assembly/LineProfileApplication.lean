import FiniteRange.Games.Assembly.LineDiscountTransfer
import FiniteRange.Games.LineContradiction

/-! L4/L5: apply the existing deterministic two-profile contradiction to
actual discount resolvents and actual finite-horizon profile extrema.
A positive central height comes from the low/high normalized value gap.
The same centered profile bounds work in both variants. -/
open Filter Topology
namespace FiniteRange.Games
noncomputable section

/-- Extend the right half-line upper bound of a high centered profile
uniformly to any finite extra interval on the left. -/
theorem right_bound_enlarge (P : ℕ → ℤ → ℝ) {ε C₀ : ℝ} (hε : 0≤ε) (hC₀ : 0≤C₀)
    (hright : ∀ i z, 0≤z → P i z-P i 0≤C₀+ε*|(z:ℝ)|)
    (hpoint : ∀ z : ℤ, ∃ C : ℝ, ∀ i, P i z-P i 0≤C) :
    ∀ h : ℕ, ∃ C≥(0:ℝ), ∀ i z, -(h:ℤ)≤z → P i z-P i 0≤C+ε*|(z:ℝ)| := by
  choose C hC using hpoint
  intro h
  let S := Finset.Icc (-(h:ℤ)) 0
  let B := C₀+∑ z ∈ S, |C z|
  have hB : 0≤B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro i z hz
  by_cases h0 : 0≤z
  · exact (hright i z h0).trans (add_le_add_left (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)) _)
  · have hmem : z∈S := Finset.mem_Icc.mpr ⟨hz,(le_of_not_ge h0)⟩
    have hh := Finset.single_le_sum (f := fun z : ℤ => |C z|) (fun _ _ => abs_nonneg _) hmem
    dsimp [B]
    linarith [hC z i,le_abs_self (C z),mul_nonneg hε (abs_nonneg (z:ℝ))]

/-- Center normalization by a positive/negative divergent reciprocal
scale, without any additional compactness claim on the functions. -/
theorem scaled_root_diverges {r v : ℕ → ℝ} {η : ℝ} (hη : 0<η)
    (hr : ∀ i, 0<r i) (hr0 : Tendsto r atTop (𝓝 0))
    (h : ∀ i, η≤r i*v i) : Tendsto v atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  let e := η/(|B|+1)
  have he : 0<e := by dsimp [e]; positivity
  filter_upwards [(tendsto_order.mp hr0).2 e he] with i hi
  have hh := (lt_div_iff₀ (show 0 < |B|+1 by positivity)).mp hi
  have h₂ : r i*B<η := by linarith only [hh,hr i,mul_le_mul_of_nonneg_left (le_abs_self B) (hr i).le]
  have h₃ : r i*B≤r i*v i := h₂.le.trans (h i)
  exact le_of_mul_le_mul_left h₃ (hr i)

namespace Game
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- L4: actual shifted resolvents, not abstract unrelated profiles. The
hypotheses are precisely the two L3 marked-root outputs after reflection. -/
theorem discount_gap_contradiction (G : Game ℤ I J) (rule : Rule) {D : ℕ} {M ε η a : ℝ}
    (hM : 0≤M) (hpay : ∀ x i j, |G.reward x i j|≤M)
    (hmove : ∀ x i j, |((G.next x i j-x:ℤ):ℝ)|≤D)
    (hε : 0<ε) (hη : 0<η) (hgain : 4*ε*(D:ℝ)<4*η)
    (δ θ : ℕ→ℝ) (hδ : ∀ i, 0<δ i) (hθ : ∀ j, 0<θ j)
    (hδ0 : Tendsto δ atTop (𝓝 0)) (hθ0 : Tendsto θ atTop (𝓝 0))
    (hhigh : ∀ i, a+3*η≤δ i*G.resolvent rule (δ i) 0)
    (hlow : ∀ j, θ j*G.resolvent rule (θ j) 0≤a-3*η)
    (C₀ : ℝ) (hC₀ : 0≤C₀)
    (hleft : ∀ j (z : ℤ), z≤0 → -C₀-ε*|(z:ℝ)|≤G.resolvent rule (θ j) z-G.resolvent rule (θ j) 0)
    (hright : ∀ h : ℕ, ∃ C≥(0:ℝ), ∀ i z, -(h:ℤ)≤z →
      G.resolvent rule (δ i) z-G.resolvent rule (δ i) 0≤C+ε*|(z:ℝ)|) : False := by
  let P := fun i z => G.resolvent rule (δ i) z-(a+2*η)/δ i
  let Q := fun j z => G.resolvent rule (θ j) z-(a-2*η)/θ j
  have hp : Tendsto (fun i => P i 0) atTop atTop := by
    apply scaled_root_diverges hη hδ hδ0
    intro i
    dsimp [P]
    rw [mul_sub,mul_div_cancel₀ _ (hδ i).ne']
    linarith [hhigh i]
  have hq' : Tendsto (fun j => -Q j 0) atTop atTop := by
    apply scaled_root_diverges hη hθ hθ0
    intro j
    dsimp [Q]
    rw [mul_neg,mul_sub,mul_div_cancel₀ _ (hθ j).ne']
    linarith [hlow j]
  have hq : Tendsto (fun j => Q j 0) atTop atBot := by
    refine tendsto_atBot.mpr fun B => ?_
    filter_upwards [hq'.eventually (eventually_ge_atTop (-B))] with j hj
    exact neg_le_neg_iff.mp hj
  have hbounded (r : ℝ) (hr : 0<r) (b : ℝ) : ∃ B, ∀ x, |G.resolvent rule r x-b/r|≤B := by
    have hrate : 0<r/(1+r) := by positivity
    have hrate' : r/(1+r)≤1 := (div_le_iff₀ (by positivity : 0<1+r)).mpr (by linarith)
    refine ⟨(M+|b|)/r,fun x => ?_⟩
    rw [resolvent,← sub_div,abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add_left (G.discountValue_bound rule hrate hrate' hM hpay x) _)) hr.le
  apply line_two_profile_contradiction (D := D) P Q hp hq
    (fun i => hbounded (δ i) (hδ i) (a+2*η)) (fun j => hbounded (θ j) (hθ j) (a-2*η))
    hε hgain C₀ hC₀
  · intro j z hz
    dsimp [Q]
    linarith [hleft j z hz]
  · intro h
    obtain ⟨C,hC,hR⟩ := hright h
    exact ⟨C,hC,fun i z hz => by dsimp [P]; linarith [hR i z hz]⟩
  intro i j x hP hQ
  obtain ⟨u,v,hstep⟩ := G.resolvent_profile_gain rule (hδ i) (hθ j) hM hpay x hP hQ
  refine ⟨G.next x u v,hmove x u v,?_⟩
  dsimp [P,Q] at *
  linarith

/-- L5: same contradiction with finite-horizon extrema. Their central
values dominate ±η times their (diverging) horizon ages. -/
theorem horizon_gap_contradiction (G : Game ℤ I J) (rule : Rule) {D : ℕ} {M ε η a : ℝ}
    (hM : 0≤M) (hpay : ∀ x i j, |G.reward x i j|≤M)
    (hmove : ∀ x i j, |((G.next x i j-x:ℤ):ℝ)|≤D)
    (hε : 0<ε) (hη : 0<η) (hgain : 4*ε*(D:ℝ)<4*η)
    (N K : ℕ→ℕ) (hN : Tendsto N atTop atTop) (hK : Tendsto K atTop atTop)
    (hhigh : ∀ i, η*(N i:ℝ)≤G.peakProfile rule (a+2*η) (N i) 0)
    (hlow : ∀ j, G.troughProfile rule (a-2*η) (K j) 0≤ -η*(K j:ℝ))
    (C₀ : ℝ) (hC₀ : 0≤C₀)
    (hleft : ∀ j (z : ℤ), z≤0 → -C₀-ε*|(z:ℝ)|≤G.troughProfile rule (a-2*η) (K j) z-G.troughProfile rule (a-2*η) (K j) 0)
    (hright : ∀ h : ℕ, ∃ C≥(0:ℝ), ∀ i z, -(h:ℤ)≤z →
      G.peakProfile rule (a+2*η) (N i) z-G.peakProfile rule (a+2*η) (N i) 0≤C+ε*|(z:ℝ)|) : False := by
  let P := fun i => G.peakProfile rule (a+2*η) (N i)
  let Q := fun j => G.troughProfile rule (a-2*η) (K j)
  have hp : Tendsto (fun i => P i 0) atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hN).eventually (eventually_ge_atTop (B/η))] with i hi
    change B/η ≤ (N i:ℝ) at hi
    exact ((div_le_iff₀ hη).mp hi).trans (by rw [mul_comm]; exact hhigh i)
  have hq : Tendsto (fun j => Q j 0) atTop atBot := by
    apply tendsto_atBot.mpr
    intro B
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hK).eventually (eventually_ge_atTop (-B/η))] with j hj
    change -B/η ≤ (K j:ℝ) at hj
    have hh := (div_le_iff₀ hη).mp hj
    dsimp [Q]
    linarith [hlow j]
  have hbound (c : ℝ) (N : ℕ) (x : ℤ) (n : Fin (N+1)) :
      |G.total rule n.val x-c*n.val|≤(M+|c|)*(N:ℝ) := by
    have hh := abs_sub (G.total rule n.val x) (c*n.val)
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(n.val:ℝ))] at hh
    have ht := G.total_bound rule hpay n.val x
    have hn : (n.val:ℝ)≤N := by exact_mod_cast (show n.val≤N by omega)
    nlinarith [mul_le_mul_of_nonneg_left hn (show 0≤M+|c| by positivity)]
  have hpbound : ∀ i, ∃ B, ∀ x, |P i x|≤B := by
    intro i
    refine ⟨(M+|a+2*η|)*(N i:ℝ),fun x => ?_⟩
    exact hbound _ _ x (argmax (fun n : Fin (N i+1) => G.total rule n.val x-(a+2*η)*n.val))
  have hqbound : ∀ j, ∃ B, ∀ x, |Q j x|≤B := by
    intro j
    refine ⟨(M+|a-2*η|)*(K j:ℝ),fun x => ?_⟩
    exact hbound _ _ x (argmin (fun n : Fin (K j+1) => G.total rule n.val x-(a-2*η)*n.val))
  apply line_two_profile_contradiction (D := D) P Q hp hq hpbound hqbound hε hgain C₀ hC₀ hleft hright
  intro i j x hP hQ
  obtain ⟨u,v,hstep⟩ := G.profile_difference_gain rule (a+2*η) (a-2*η) (N i) (K j) x hP hQ
  refine ⟨G.next x u v,hmove x u v,?_⟩
  dsimp [P,Q] at *
  linarith

end Game
end
end FiniteRange.Games
