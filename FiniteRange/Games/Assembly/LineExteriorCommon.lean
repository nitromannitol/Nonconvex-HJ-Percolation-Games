import FiniteRange.Games.Assembly.LineFairExterior

/-! L8/L9. The one-sided and two-sided contact events use the same
absolute-distance bound. A corrector, when required, is independent of
the contact witness. All exterior constants precede the sample and R. -/
open Set Filter Topology FiniteRange.Shared
namespace FiniteRange.Games
noncomputable section
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def LineTieCorrection (q : I→J→ℤ) (g : ℤ→I→J→ℝ) (D : ℕ) (k : ℤ)
    (C C' window E₀ c k₁ : ℝ) : Prop :=
  ∃ Φ : ℤ→ℝ, StrictAnti Φ ∧ Φ (k+(D:ℤ))=C*((k:ℝ)+(D:ℝ))+1 ∧
    (∀ x : ℤ, -(2*window)≤(x:ℝ) → x≤k+(D:ℤ) → Φ x≤C'*(|(x:ℝ)|+E₀)) ∧
    ((∃ b', b'<c ∧ ∀ x, Φ x-b'≤(latticeGame q g).S .fair Φ x) ∨
      (∀ x, (latticeGame q g).S .fair Φ x≤Φ x-k₁))

def NeedsLineCorrection (rule : Rule) (q : I→J→ℤ) (k : ℤ) (both : Prop) : Prop :=
  rule=.fair ∧ ¬both ∧ ¬(k=1 ∧ maxFirstMove q=0 ∧ minFirstMove q=0)

theorem line_contact_one_direction (G : Game ℤ I J) (rule : Rule) (D c R C : ℝ)
    (k : ℤ) (hk : 1≤k) (both : Prop) (W : ℤ→ℝ)
    (hcontact : G.IsLineContact rule D c R 0
      (fun x z => k≤z-x ∨ (both ∧ k≤x-z)) (fun x z => C*|((z-x:ℤ):ℝ)|) W) :
    G.IsLineContact rule D c R 0
      (fun x z => k≤z-x) (fun x z => C*((z-x:ℤ):ℝ)) W := by
  refine ⟨hcontact.1,hcontact.2.1,?_,hcontact.2.2.2⟩
  intro x z hx hz horder
  have hh := hcontact.2.2.1 x z hx hz (Or.inl horder)
  have hpos : 0≤((z-x:ℤ):ℝ) := by exact_mod_cast (show 0≤z-x by omega)
  change W z - W x ≤ C * |((z-x:ℤ):ℝ)| at hh
  rwa [abs_of_nonneg hpos] at hh

/-- Common single-coefficient deterministic implication, allowing the
same two-sided ordered event for fair and fixed order. In a fair
one-sided case other than the zero pair at cutoff one, the auxiliary
corrector suffices. -/
theorem line_exterior_common (rule : Rule) (q : I→J→ℤ) (h : ℝ→ℝ) (both : Prop)
    {D : ℕ} (hD : 1≤D) (hmove : ∀ i j, |q i j|≤(D:ℤ)) {k : ℤ} (hk : 1≤k)
    {C C' M u k₁ c : ℝ} (hC : 0≤C) (hC' : 0≤C') (hM : 0≤M)
    (h₀ : h 0<u) (hu : u<k₁) (hc : k₁<c)
    (hdist : ∀ x y : ℤ, dist x y=|((y-x:ℤ):ℝ)|) :
    ∃ ω A ξ γ τ₀ : ℝ, 0<ω ∧ 0<A ∧ 0<ξ ∧ 0<γ ∧ 0<τ₀ ∧
      ∀ᶠ R : ℝ in atTop, ∀ (g : ℤ→I→J→ℝ), (∀ x i j, |g x i j|≤M) →
      ∀ W : ℤ→ℝ, (latticeGame q g).IsLineContact rule D c R 0
        (fun x z => k≤z-x ∨ (both ∧ k≤x-z)) (fun x z => C*|((z-x:ℤ):ℝ)|) W →
      (NeedsLineCorrection rule q k both →
        LineTieCorrection q g D k C C' (ω*R) (max 1 (Real.sqrt R)) c k₁) →
      LineExteriorGood (latticeGame q g) rule h D A ξ γ τ₀ R →
      (∃ᶠ t : ℕ in atTop, (latticeGame q g).average rule t k<u) → False := by
  let b := (k₁+c)/2
  let k₂ := (k₁+b)/2
  have hb : k₁<b := by dsimp [b]; linarith only [hc]
  have hbc : b<c := by dsimp [b]; linarith only [hc]
  have h₁₂ : k₁<k₂ := by dsimp [k₂]; linarith only [hb]
  have h₂b : k₂<b := by dsimp [k₂]; linarith only [hb]
  have hhb : h 0≤b := h₀.le.trans (hu.le.trans hb.le)
  by_cases hfair : rule=.fair
  · subst rule
    obtain ⟨ω,A,ξ,γ,τ₀,hω,hA,hξ,hγ,hτ₀,hR⟩ :=
      fair_line_exterior (I:=I) (J:=J) h hD hk hC hC' hM hhb hu h₁₂ h₂b hbc hdist
    refine ⟨ω,A,ξ,γ,τ₀,hω,hA,hξ,hγ,hτ₀,?_⟩
    filter_upwards [hR] with R hr g hpay W hcontact hcorrect hgood hlow
    have haux : FairLineAux q g W D k C C' R (ω*R) (max 1 (Real.sqrt R)) c k₁ := by
      by_cases hb' : both
      · refine Or.inl ⟨hcontact.1,hcontact.2.1,?_,hcontact.2.2.2⟩
        intro x z hx hz ho
        exact hcontact.2.2.1 x z hx hz (ho.imp id fun h => ⟨hb',h⟩)
      by_cases hz : k=1 ∧ maxFirstMove q=0 ∧ minFirstMove q=0
      · exact Or.inr (Or.inl hz)
      exact Or.inr (Or.inr (hcorrect ⟨rfl,hb',hz⟩))
    exact hr q g hmove hpay W
      (line_contact_one_direction (latticeGame q g) .fair D c R C k hk both W hcontact) haux hgood hlow
  · obtain ⟨A,ξ,γ,τ₀,hA,hξ,hγ,hτ₀,hR⟩ :=
      Game.fixed_order_line_exterior (I:=I) (J:=J) rule hfair h hD hk hC hM hhb hu h₁₂ h₂b hbc hdist
    refine ⟨1,A,ξ,γ,τ₀,one_pos,hA,hξ,hγ,hτ₀,?_⟩
    filter_upwards [hR] with R hr g hpay W hcontact _ hgood hlow
    have hm : ∀ x i j, dist ((latticeGame q g).next x i j) x≤(D:ℝ) := by
      intro x i j
      change dist (x+q i j) x≤_
      rw [hdist,show x-(x+q i j)= -(q i j) by omega,Int.cast_neg,abs_neg]
      exact_mod_cast hmove i j
    exact hr (latticeGame q g) hm hpay W
      (line_contact_one_direction (latticeGame q g) rule D c R C k hk both W hcontact) hgood hlow

end
end FiniteRange.Games
