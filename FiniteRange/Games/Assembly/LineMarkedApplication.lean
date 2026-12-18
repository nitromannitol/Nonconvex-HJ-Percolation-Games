import FiniteRange.Games.Assembly.LineProfileApplication
import FiniteRange.Games.Assembly.LineRootTransfer

/-! L4/L5 application to the two recurrent marked roots on a genuine
integer lattice. Reflection gives the high root estimate, the finite
m-step cost shifts both marked sites to zero, and the root cutoffs are
removed by reindexing the sequences. -/
open Filter Topology
namespace FiniteRange.Games
noncomputable section

/-- The reflected profile has the correspondingly reflected one-sided
cost. This formula does not require a second direction of comparison. -/
theorem reflected_line_cost (F K : ℤ → ℝ) (m : ℤ)
    (hc : ∀ x, F x≤F (x+m)+K x) :
    ∀ x, -F (-x)≤ -F (-(x+m))+K (-x-m) := by
  intro x
  have h := hc (-x-m)
  rw [sub_add_cancel] at h
  rw [show -(x+m)=-x-m by ring]
  linarith

/-- Shift the reflected high-root bound back to the original coordinate.
The per-site estimates allow enlargement to any fixed left interval. -/
theorem reflected_root_right (F : ℕ → ℤ → ℝ) {C ε : ℝ} (hC : 0≤C) (hε : 0≤ε)
    (hleft : ∀ i (z : ℤ), z≤0 → -C-ε*|(z:ℝ)|≤ -F i (-z)-(-F i (-0)))
    (hpoint : ∀ z, ∃ B : ℝ, ∀ i, -B≤ -F i (-z)-(-F i (-0))) :
    ∀ h : ℕ, ∃ B≥(0:ℝ), ∀ i z, -(h:ℤ)≤z → F i z-F i 0≤B+ε*|(z:ℝ)| := by
  apply right_bound_enlarge F hε hC
  · intro i z hz
    have hh := hleft i (-z) (by omega)
    simp only [Int.cast_neg,abs_neg,neg_neg,neg_zero] at hh
    linarith
  · intro z
    obtain ⟨B,hB⟩ := hpoint (-z)
    refine ⟨B,fun i => ?_⟩
    have hh := hB i
    simp only [neg_neg,neg_zero] at hh
    linarith

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- L4 full deterministic contradiction starting from recurrent marked
low and high resolvent roots. The positive and negative marked sites may
be different fixed points in their respective m-progressions. -/
theorem lattice_discount_marked_contradiction (q : I → J → ℤ) (g : ℤ → I → J → ℝ)
    (rule : Rule) {D : ℕ} {M a η ε cutoff : ℝ} (hM : 0≤M)
    (hpay : ∀ x i j, |g x i j|≤M) (hmove : ∀ i j, |(q i j:ℝ)|≤D)
    (hη : 0<η) (hε : 0<ε) (hgain : 4*ε*(D:ℝ)<4*η)
    {m : ℤ} (hm : 0<m) (K : ℤ→ℝ) (hK : ∀ x, 0≤K x)
    (δ θ : ℕ→ℝ) (hδ : ∀ i, 0<δ i) (hθ : ∀ j, 0<θ j)
    (hδcut : ∀ i, δ i≤cutoff) (hθcut : ∀ j, θ j≤cutoff)
    (hδ0 : Tendsto δ atTop (𝓝 0)) (hθ0 : Tendsto θ atTop (𝓝 0))
    (hcost : ∀ r, 0<r → r≤cutoff → ∀ x, (latticeGame q g).resolvent rule r x≤
      (latticeGame q g).resolvent rule r (x+m)+K x)
    (nlow nhigh : ℕ)
    (hlow : ∀ j, θ j*(latticeGame q g).resolvent rule (θ j) ((nlow:ℤ)*m)≤a-4*η)
    (hL : ∀ j z, z≤(nlow:ℤ)*m →
      -ε*((nlow:ℝ)*m-z)≤(latticeGame q g).resolvent rule (θ j) z-
        (latticeGame q g).resolvent rule (θ j) ((nlow:ℤ)*m))
    (hhigh : ∀ i, a+4*η≤δ i*(latticeGame q g).resolvent rule (δ i) (-((nhigh:ℤ)*m)))
    (hH : ∀ i z, -((nhigh:ℤ)*m)≤z →
      (latticeGame q g).resolvent rule (δ i) z-
        (latticeGame q g).resolvent rule (δ i) (-((nhigh:ℤ)*m))≤ε*((z:ℝ)+(nhigh:ℝ)*m)) : False := by
  let G := latticeGame q g
  let F := fun j => G.resolvent rule (θ j)
  let H := fun i => G.resolvent rule (δ i)
  obtain ⟨hl,⟨C₀,hC₀,hleft⟩,_⟩ := line_marked_root F K θ hη hε.le hm hK hθ hθ0
    (fun j => hcost (θ j) (hθ j) (hθcut j)) nlow hlow hL
  let Hr := fun i (z : ℤ) => -H i (-z)
  let Kr := fun z : ℤ => K (-z-m)
  have hcost' : ∀ i z, Hr i z≤Hr i (z+m)+Kr z := fun i =>
    reflected_line_cost (H i) K m (hcost (δ i) (hδ i) (hδcut i))
  have hlow' : ∀ i, δ i*Hr i ((nhigh:ℤ)*m)≤ -a-4*η := by
    intro i
    dsimp [Hr,H,G]
    nlinarith [hhigh i]
  have hL' : ∀ i z, z≤(nhigh:ℤ)*m → Hr i z-Hr i ((nhigh:ℤ)*m)≥ -ε*((nhigh:ℝ)*m-z) := by
    intro i z hz
    have hh := hH i (-z) (by omega)
    dsimp [Hr,H,G]
    push_cast at hh
    linarith
  obtain ⟨hh,⟨C,hC,hR⟩,hpoint⟩ := line_marked_root Hr Kr δ hη hε.le hm
    (fun z => hK _) hδ hδ0 hcost' nhigh hlow' hL'
  have hright := reflected_root_right H hC hε.le hR hpoint
  obtain ⟨il,hil⟩ := eventually_atTop.mp hl
  obtain ⟨ih,hih⟩ := eventually_atTop.mp hh
  let θ' := fun j => θ (j+il)
  let δ' := fun i => δ (i+ih)
  apply G.discount_gap_contradiction rule (a := a) (D := D) hM hpay (fun x i j => by
    change |((x+q i j-x:ℤ):ℝ)|≤D
    simpa using hmove i j) hε hη hgain δ' θ'
    (fun i => hδ _) (fun j => hθ _) (hδ0.comp (tendsto_add_atTop_nat ih)) (hθ0.comp (tendsto_add_atTop_nat il)) (C₀ := C₀)
  · intro i
    have h := hih (i+ih) (by omega)
    dsimp [Hr,H,δ'] at h ⊢
    nlinarith
  · intro j
    exact (hil (j+il) (by omega)).le
  · exact hC₀
  · exact fun j z hz => hleft (j+il) z hz
  intro n
  obtain ⟨B,hB,hb⟩ := hright n
  exact ⟨B,hB,fun i z hz => hb (i+ih) z hz⟩

/-- L5 full deterministic horizon-peak version. Apply the low-root
argument to Q and the reflected negative of P using the same canonical
one-sided cost for all finite ages. -/
theorem lattice_horizon_marked_contradiction (q : I → J → ℤ) (g : ℤ → I → J → ℝ)
    (rule : Rule) {D : ℕ} {M a η ε : ℝ} (hM : 0≤M)
    (hpay : ∀ x i j, |g x i j|≤M) (hmove : ∀ i j, |(q i j:ℝ)|≤D)
    (hη : 0<η) (hε : 0<ε) (hgain : 4*ε*(D:ℝ)<4*η)
    {m : ℤ} (hm : 0<m) (K : ℤ→ℝ) (hK : ∀ x, 0≤K x)
    (N L : ℕ→ℕ) (hN : ∀ i, 0<N i) (hL : ∀ j, 0<L j)
    (hN0 : Tendsto N atTop atTop) (hL0 : Tendsto L atTop atTop)
    (hcost : ∀ n x, (latticeGame q g).total rule n x≤(latticeGame q g).total rule n (x+m)+K x)
    (nlow nhigh : ℕ)
    (hlow : ∀ j, (latticeGame q g).troughProfile rule (a-2*η) (L j) ((nlow:ℤ)*m)≤ -2*η*(L j:ℝ))
    (hleft : ∀ j z, z≤(nlow:ℤ)*m → -ε*((nlow:ℝ)*m-z)≤
      (latticeGame q g).troughProfile rule (a-2*η) (L j) z-
      (latticeGame q g).troughProfile rule (a-2*η) (L j) ((nlow:ℤ)*m))
    (hhigh : ∀ i, 2*η*(N i:ℝ)≤(latticeGame q g).peakProfile rule (a+2*η) (N i) (-((nhigh:ℤ)*m)))
    (hright : ∀ i z, -((nhigh:ℤ)*m)≤z →
      (latticeGame q g).peakProfile rule (a+2*η) (N i) z-
      (latticeGame q g).peakProfile rule (a+2*η) (N i) (-((nhigh:ℤ)*m))≤ε*((z:ℝ)+(nhigh:ℝ)*m)) : False := by
  let G := latticeGame q g
  let P := fun i => G.peakProfile rule (a+2*η) (N i)
  let Q := fun j => G.troughProfile rule (a-2*η) (L j)
  let δ := fun i => (N i:ℝ)⁻¹
  let θ := fun j => (L j:ℝ)⁻¹
  have hδ : ∀ i, 0<δ i := fun i => inv_pos.mpr (by exact_mod_cast hN i)
  have hθ : ∀ j, 0<θ j := fun j => inv_pos.mpr (by exact_mod_cast hL j)
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN0)
  have hθ0 : Tendsto θ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hL0)
  have hPcost : ∀ i x, P i x≤P i (x+m)+K x := fun i x =>
    (G.profile_cost rule (a+2*η) (N i) x (x+m) (K x) (fun n _ => hcost n x)).1
  have hQcost : ∀ j x, Q j x≤Q j (x+m)+K x := fun j x =>
    (G.profile_cost rule (a-2*η) (L j) x (x+m) (K x) (fun n _ => hcost n x)).2
  have hl0 : ∀ j, θ j*Q j ((nlow:ℤ)*m)≤2*η-4*η := by
    intro j
    have hpos : 0<(L j:ℝ) := by exact_mod_cast hL j
    change (L j:ℝ)⁻¹*Q j ((nlow:ℤ)*m)≤_
    rw [mul_comm,← div_eq_mul_inv]
    apply (div_le_iff₀ hpos).mpr
    linarith [hlow j]
  obtain ⟨hl,⟨C₀,hC₀,hL'⟩,_⟩ := line_marked_root Q K θ (a := 2*η) hη hε.le hm hK hθ hθ0 hQcost nlow hl0 hleft
  let Pr := fun i (z : ℤ) => -P i (-z)
  let Kr := fun z : ℤ => K (-z-m)
  have hPcost' : ∀ i z, Pr i z≤Pr i (z+m)+Kr z := fun i => reflected_line_cost (P i) K m (hPcost i)
  have hh0 : ∀ i, δ i*Pr i ((nhigh:ℤ)*m)≤2*η-4*η := by
    intro i
    have hpos : 0<(N i:ℝ) := by exact_mod_cast hN i
    change (N i:ℝ)⁻¹*(-P i (-((nhigh:ℤ)*m)))≤_
    rw [mul_comm,← div_eq_mul_inv]
    apply (div_le_iff₀ hpos).mpr
    linarith [hhigh i]
  have hH : ∀ i z, z≤(nhigh:ℤ)*m → Pr i z-Pr i ((nhigh:ℤ)*m)≥ -ε*((nhigh:ℝ)*m-z) := by
    intro i z hz
    have hh := hright i (-z) (by omega)
    dsimp [Pr,P,G]
    push_cast at hh
    linarith
  obtain ⟨hh,⟨C,hC,hR⟩,hpoint⟩ := line_marked_root Pr Kr δ (a := 2*η) hη hε.le hm
    (fun z => hK _) hδ hδ0 hPcost' nhigh hh0 hH
  have hR' := reflected_root_right P hC hε.le hR hpoint
  obtain ⟨il,hil⟩ := eventually_atTop.mp hl
  obtain ⟨ih,hih⟩ := eventually_atTop.mp hh
  let L' := fun j => L (j+il)
  let N' := fun i => N (i+ih)
  apply G.horizon_gap_contradiction rule (a := a) (D := D) hM hpay (fun x i j => by
    change |((x+q i j-x:ℤ):ℝ)|≤D
    simpa using hmove i j) hε hη hgain N' L'
    (hN0.comp (tendsto_add_atTop_nat ih)) (hL0.comp (tendsto_add_atTop_nat il)) (C₀ := C₀)
  · intro i
    have h := hih (i+ih) (by omega)
    dsimp [Pr,δ] at h
    rw [mul_comm,← div_eq_mul_inv] at h
    have h' := (div_lt_iff₀ (show 0<(N (i+ih):ℝ) by exact_mod_cast hN _)).mp h
    dsimp [N',P] at *
    nlinarith
  · intro j
    have h := hil (j+il) (by omega)
    dsimp [θ] at h
    rw [mul_comm,← div_eq_mul_inv] at h
    have h' := (div_lt_iff₀ (show 0<(L (j+il):ℝ) by exact_mod_cast hL _)).mp h
    dsimp [L',Q] at *
    nlinarith
  · exact hC₀
  · exact fun j z hz => hL' (j+il) z hz
  intro n
  obtain ⟨B,hB,hb⟩ := hR' n
  exact ⟨B,hB,fun i z hz => hb (i+ih) z hz⟩

end
end FiniteRange.Games
