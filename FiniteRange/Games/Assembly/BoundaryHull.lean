import FiniteRange.Games.Assembly.BoundaryBody
import FiniteRange.Games.Assembly.HullRingScale

/-! H9. Actual H7 tests at a recentered contact, inside the successful
H8 ring. The contact cutoff controls both height and integer age. -/
open Set Metric FiniteRange.Shared
open scoped RealInnerProductSpace
namespace FiniteRange.Games
noncomputable section
variable {E X I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [PseudoMetricSpace X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- The selected local-contact data for a high observation. It is enough
to control positive integer ages when distance, height and age are below
the common cutoff. -/
def BoundaryContact (G : Game X I J) (rule : Rule) (pos : X→E)
    (p : E) (z : X) (W : X→ℝ) (c cutoff : ℝ) : Prop :=
  W z=0 ∧ (∀ x, 0≤W x) ∧
    ∀ (x : X) (t : ℕ), dist x z≤cutoff → W x≤cutoff →
      0<t → (t:ℝ)≤cutoff →
      (G.S rule)^[t] (fun x => ⟪p,pos x⟫+W x) x≤
        ⟪p,pos x⟫+W x-c*t

def BoundaryExteriorGood (G : Game X I J) (rule : Rule) (pos : X→E)
    (U V : E→ℝ) (p : E) (x₀ : X) (A ξ T₀ Kext : ℝ) : Prop :=
  ∀ (q : E) (x : X) (t : ℕ), ‖q-p‖≤A → 0<t → T₀≤(t:ℝ) →
    dist x x₀≤Kext*t →
    V q-ξ≤(G.tilt (fun y => ⟪q,pos y⟫)).average rule t x ∧
      (G.tilt (fun y => ⟪q,pos y⟫)).average rule t x≤U q+ξ

theorem boundary_hull_margin (G : Game X I J) (rule : Rule) (pos : X→E)
    (hdist : ∀ x y, dist x y=‖pos x-pos y‖)
    (p : E) (y z : X) (W : X→ℝ)
    {D A b c δ H u w Cshift cutoff slack : ℝ}
    {n : ℕ} {q : ℕ→E} {Low : Set E}
    (hD : 1≤D) (hmove : ∀ x i j, dist (G.next x i j) x≤D)
    (hA : 2≤A) (hH : 2≤H) (hu : 1≤u) (hC : 0≤Cshift)
    (hbc : b<c) (hδ : 0<δ) (hδ' : δ≤1/8)
    (hgap : 4*δ≤(c-b)/(128*D)) (hslack : b+slack≤(b+c)/2)
    (hlist : SlopeList Low 0 δ A q n) (hq : ∀ i≤n, ‖q i‖≤A)
    (hcenter : dist z y≤Cshift*u)
    (hw₁ : (2*Cshift+64*D+2)*(2^(n+1)*H)≤w)
    (hw₂ : 2*(2^(n+1)*H)≤w) (hw₃ : 2*Cshift≤w^2)
    (hsize : 64*D≤(w*u)/(2^(n+1)*H))
    (hbudget : (A+1)*(2^(n+1)*H)*(w*u)≤cutoff)
    (hcontact : BoundaryContact G rule pos p z W c cutoff)
    (ball : X→ℕ→Finset X) (hball : ∀ x t v, v∈ball x t ↔ dist v x≤D*t)
    (hring : ∀ x (t : ℕ), u≤dist x y → dist x y≤w^2*u → u≤(t:ℝ) →
      D*t≤dist x y/8 → ∀ i≤n,
        (G.tilt (fun v => ⟪p+q i,pos v⟫)).total rule t x≤(b+slack)*t) :
    ∀ x, w*u/H≤dist x z → dist x z≤H*(w*u) →
      ∀ r∈slopeBody (slopeHull q n) δ A, ⟪r,pos x-pos z⟫+2*δ*dist x z≤W x := by
  let J₀ := (2:ℝ)^(n+1)*H
  let s := w*u
  have hD0 : 0<D := zero_lt_one.trans_le hD
  have hJ : 1≤J₀ := by
    have hh := one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n := n+1)
    dsimp [J₀]
    nlinarith only [hh,hH,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hH)]
  have hw : 0<w := by linarith only [hw₂,hJ]
  have hs : 0<s := mul_pos hw (zero_lt_one.trans_le hu)
  have hJ0 : 0<J₀ := zero_lt_one.trans_le hJ
  have hbounds (x : X) (hx : DiscreteBand s J₀ 0 (pos x-pos z)) :
      s/J₀≤dist x z ∧ dist x z≤J₀*s := by
    rw [hdist]
    refine ⟨(div_le_iff₀ hJ0).mpr ?_,?_⟩
    · simpa [DiscreteBand,mul_comm] using hx.1
    · simpa [DiscreteBand] using hx.2
  have hhull := G.discrete_hull_margin rule pos hdist (pos z) p W hD0 hmove hA hs hJ0
    hsize hbc hδ hδ' hgap hlist hq hcontact.2.1 ball hball (fun _ => True)
    (fun _ _ _ _ => trivial) (by
      intro x _ hband hW
      obtain ⟨hl,hr⟩ := hbounds x hband
      have hb := hull_ring_test hu hJ hC hD0 hw₁ hw₂ hw₃ hcenter hl hr
      let t := ⌊‖pos x-pos z‖/(32*D)⌋₊
      rw [hdist x z] at hl hr
      have ht : u≤(t:ℝ) := by simpa only [hdist x z] using hb.2.2.1
      have ht0 : 0<t := by exact_mod_cast (show 0<(t:ℝ) by linarith only [hu,ht])
      have htime : (t:ℝ)≤‖pos x-pos z‖ := by
        apply (Nat.floor_le (by positivity : 0≤‖pos x-pos z‖/(32*D))).trans
        exact div_le_self (norm_nonneg _) (by linarith only [hD])
      have hb' : (A+1)*‖pos x-pos z‖≤cutoff := by
        have hh := mul_le_mul_of_nonneg_left hr (show 0≤A+1 by linarith only [hA])
        exact hh.trans (by simpa only [J₀,s,mul_assoc] using hbudget)
      have hx : ‖pos x-pos z‖≤cutoff := by
        have hh := mul_le_mul_of_nonneg_right (show 1≤A+1 by linarith only [hA])
          (norm_nonneg (pos x-pos z))
        linarith only [hh,hb']
      exact hcontact.2.2 x t (by rwa [hdist]) (hW.trans hb') ht0 (htime.trans hx))
    (by
      intro x _ hband i hi
      obtain ⟨hl,hr⟩ := hbounds x hband
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hull_ring_test hu hJ hC hD0 hw₁ hw₂ hw₃ hcenter hl hr
      have hlo := hring x ⌊dist x z/(32*D)⌋₊ h₁ h₂ h₃ h₄ i hi
      rw [hdist x z] at hlo
      exact hlo.trans (mul_le_mul_of_nonneg_right hslack (by positivity)))
  intro x hl hr r hq'
  rw [hdist] at hl hr ⊢
  have hband : DiscreteBand s J₀ (n+1) (pos x-pos z) :=
    (final_discrete_band (n := n) (zero_lt_one.trans_le (one_le_two.trans hH))).2 ⟨hl,hr⟩
  exact hhull x trivial hband r hq'

end
end FiniteRange.Games
