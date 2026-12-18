import FiniteRange.Shared.Radial

/-! The radial growth hypothesis for the zero diffusion reduction. -/
open Filter Topology Finset
namespace FiniteRange.HJ

def RadialBounds {d : ℕ} (H : Hamiltonian d) :=
  ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧ Monotone f ∧ Monotone g ∧
    Tendsto f atTop atTop ∧ Tendsto g atTop atTop ∧
    ∀ p x, f ‖p‖ ≤ H p x ∧ H p x ≤ g ‖p‖

variable {Ω : Type*} {d : ℕ} {H : Ω → Hamiltonian d}

theorem radial_bounds (hc : UniformCoercivity H)
    (hb : ∀ P ≥ (1:ℝ), ∃ A ≥ 0, MomentumBound H P A) (ω : Ω) :
    RadialBounds (H ω) := by
  obtain ⟨R,hR,hg⟩ := hc 0
  obtain ⟨A,hA,hbd⟩ := hb (max 1 R) (le_max_left _ _)
  have hl (p x : Space d) : -A ≤ H ω p x := by
    rcases le_total R ‖p‖ with h | h
    · exact (neg_nonpos.mpr hA).trans (hg ω p x h)
    exact (abs_le.mp (hbd ω p x (le_max_of_le_right h))).1
  choose r hr h₁ using fun n : ℕ => hc (n+1)
  let b := fun n : ℕ => (n:ℝ) + r n
  have hb' (n : ℕ) : (n:ℝ) ≤ b n := le_add_of_nonneg_right (hr n)
  let f := fun t => rampSum (fun _ => 1) b t - A
  have hf := rampSum_mono (fun _ => zero_le_one) hb'
  have hlow (p x : Space d) : f ‖p‖ ≤ H ω p x := by
    obtain ⟨N,hN⟩ := exists_nat_gt ‖p‖
    unfold f
    rw [rampSum_cut _ hb' hN.le,sub_le_iff_le_add]
    clear hN
    induction N with
    | zero => simpa using (show 0 ≤ H ω p x + A by linarith [hl p x])
    | succ N ih =>
      rw [sum_range_succ]
      by_cases h : ‖p‖ ≤ b N
      · rwa [max_eq_left (sub_nonpos.mpr h),min_eq_right zero_le_one,mul_zero,add_zero]
      have he : r N ≤ ‖p‖ :=
        (le_add_of_nonneg_left (Nat.cast_nonneg N)).trans (lt_of_not_ge h).le
      have hu : ∑ i ∈ range N, (1:ℝ)*min 1 (max 0 (‖p‖-b i)) ≤ N := by
        simpa using sum_le_sum (s := range N)
          (f := fun i => (1:ℝ)*min 1 (max 0 (‖p‖-b i))) (g := fun _ => (1:ℝ))
          (fun i _ => by rw [one_mul]; exact min_le_left _ _)
      rw [one_mul]
      linarith [h₁ N ω p x he,min_le_left (1:ℝ) (max 0 (‖p‖-b N))]
  choose B hB h₂ using fun n : ℕ => hb ((n:ℝ)+1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let a := fun n : ℕ => B n + n
  let g := fun t => rampSum a (fun n => (n:ℝ)) (t+1)
  have ha (n) : 0 ≤ a n := add_nonneg (hB n) (Nat.cast_nonneg _)
  have hmono : Monotone g := fun _ _ ht =>
    rampSum_mono ha (b := fun n => (n:ℝ)) (fun _ => le_rfl) (by linarith)
  have hu (n : ℕ) (t : ℝ) (ht : (n:ℝ) ≤ t) : B n + n ≤ g t :=
    rampSum_lower ha (b := fun n => (n:ℝ)) (n := n) (fun _ => le_rfl) (by linarith)
  refine ⟨f,g,(rampSum_continuous _ hb').sub continuous_const,
    (rampSum_continuous a (b := fun n => ↑n) (fun _ => le_rfl)).comp
      (continuous_id.add continuous_const),fun t s ht => sub_le_sub_right (hf ht) _,
    hmono,?_,?_,fun p x => ⟨hlow p x,?_⟩⟩
  · apply tendsto_atTop.mpr
    intro z
    filter_upwards [(rampSum_units hb').eventually (eventually_ge_atTop (z+A))] with t ht
    exact le_sub_iff_add_le.mpr ht
  · apply hmono.tendsto_atTop_atTop
    intro z
    obtain ⟨n,hn⟩ := exists_nat_gt z
    exact ⟨n,hn.le.trans ((le_add_of_nonneg_left (hB n)).trans (hu n n le_rfl))⟩
  let n := ⌊‖p‖⌋₊
  exact (le_abs_self _).trans ((h₂ n ω p x (Nat.lt_floor_add_one _).le).trans
    ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (hu n _ (Nat.floor_le (norm_nonneg _)))))

end FiniteRange.HJ
