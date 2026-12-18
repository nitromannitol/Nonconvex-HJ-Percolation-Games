import FiniteRange.Games.TestBounds

/-! C5: the long and short tests have uniformly positive probabilities at
all sufficiently large even scales, under exactly X10 and X12. -/

open Filter Topology MeasureTheory ProbabilityTheory

namespace FiniteRange.Games.Counterexample

noncomputable section

theorem stripOffset_tendsto {w : ℕ → ℕ} (hw : Tendsto w atTop atTop) :
    Tendsto (fun m => (stripOffset (w m):ℤ)) atTop atTop := by
  have hNat : Tendsto (fun m => stripOffset (w m)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [tendsto_atTop.mp hw (8*n)] with m hm
    unfold stripOffset
    omega
  exact tendsto_natCast_atTop_atTop.comp hNat

/-- Long-test lower probability with fixed L, at all large even m. -/
theorem longTest_positive_probability (p : unitInterval) (w : ℕ → ℕ)
    (hX10 : X10CriticalRectangles p w) {L : ℕ} (hL : 2 < L) :
    ∃ c > 0, ∀ᶠ m : ℕ in atTop, Even (m:ℤ) →
      c ≤ (bondLaw PlaneSite p).real
        {ω | LongTest ω (stripOffset (w m)) (roundedWidth (w m)) (m:ℤ) (L:ℤ)} := by
  obtain ⟨c,hc,hrect⟩ := hX10.lower
  refine ⟨c^(2*(3*(L-1)+1)+1),pow_pos hc _,?_⟩
  filter_upwards [hrect,tendsto_atTop.mp hX10.width_tendsto 4] with m hm hw
  intro hmEven
  obtain ⟨hW,hwidth⟩ := rounded_width_bounds (w m) hw
  exact longTest_probability_lower p (by positivity : 0 ≤ (w m:ℤ))
    (by exact_mod_cast hW) (by positivity) (by exact_mod_cast hwidth)
    (by positivity) hmEven (rounded_width_even (w m)) (strip_offset_even (w m))
    hL hc.le hm.2.1 hm.1

theorem shortTest_positive_probability (p : unitInterval) (w : ℕ → ℕ)
    (hX10 : X10CriticalRectangles p w) (hX12 : X12CrossingUpper p w)
    {L : ℕ} (hL : 2 < L) :
    ∃ c > 0, ∀ᶠ m : ℕ in atTop, Even (m:ℤ) →
      c ≤ (bondLaw PlaneSite p).real
        {ω | ShortTest ω (stripOffset (w m)) (roundedWidth (w m)) (m:ℤ) (L:ℤ)} := by
  obtain ⟨c,hc,hrect⟩ := hX10.lower
  obtain ⟨cL,hcL,hside⟩ := hX12 (L+2) (by omega)
  refine ⟨c*cL^2,mul_pos hc (pow_pos hcL _),?_⟩
  filter_upwards [hrect,hside,tendsto_atTop.mp hX10.width_tendsto 4] with m hm hupper hw
  intro hmEven
  obtain ⟨hW,hwidth⟩ := rounded_width_bounds (w m) hw
  exact shortTest_probability_lower p (by positivity : 0 ≤ (w m:ℤ))
    (by exact_mod_cast hW) (by positivity) (by exact_mod_cast hwidth)
    (by positivity) hmEven (rounded_width_even (w m)) (strip_offset_even (w m))
    hc.le hcL.le hm.2.2 (by simpa only [Nat.cast_add,Nat.cast_ofNat] using hupper)

/-- Site projection of a finite flattened bond support. This allows using
the entire site vectors for the escaping-event independence argument. -/
def supportSites {X : Type*} (S : Finset (X×Bool)) : Finset X := by
  classical
  exact S.image Prod.fst

theorem supportSites_agree {X : Type*} (S : Finset (X×Bool)) {E : Set (BondField X)}
    (h : ReadsOnly E S) (ω ω' : BondField X)
    (hagree : ∀ x ∈ supportSites S, ω x = ω' x) : ω ∈ E ↔ ω' ∈ E := by
  classical
  apply h
  intro a ha
  exact congrFun (hagree a.1 (Finset.mem_image.mpr ⟨a,ha,rfl⟩)) a.2

theorem supportSites_escape {X : Type*} (S : ℕ → Finset (X×Bool))
    (h : ∀ z, ∀ᶠ n in atTop, z ∉ S n) (x : X) :
    ∀ᶠ n in atTop, x ∉ supportSites (S n) := by
  classical
  filter_upwards [h (x,false),h (x,true)] with n hf ht
  intro hx
  obtain ⟨⟨z,i⟩,hz,hzx⟩ := Finset.mem_image.mp hx
  change z=x at hzx
  subst z
  cases i
  · exact hf hz
  · exact ht hz

end
end FiniteRange.Games.Counterexample
