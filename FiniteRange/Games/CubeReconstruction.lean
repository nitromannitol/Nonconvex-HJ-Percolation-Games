import FiniteRange.Games.CubeDeletion
import FiniteRange.Games.CoreLaw

/-! O2: choose the finite union of all simple-path departure sites.
The independent core reconstruction agrees with the phase-masked
payoff on this set, so the actual simple-path maxima coincide. -/

open MeasureTheory ProbabilityTheory

namespace FiniteRange.Games

noncomputable section

universe u

variable {Ω : Type*} {A : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype A] [Nonempty A] {d : ℕ}

def simpleSupport (q : A → Site d) (x : Site d) (n : ℕ) : Finset (Site d) :=
  (simpleWords q x n).biUnion (fun v => (pathDepartures q x v).toFinset)

theorem simpleSupport_contains (q : A → Site d) (x : Site d) (n : ℕ) (v : List A)
    (hv : v.length≤n) (hnd : (pathVertices q x v).Nodup) :
    ∀ y∈pathDepartures q x v, y∈simpleSupport q x n := by
  intro y hy
  exact Finset.mem_biUnion.mpr ⟨v,(mem_simpleWords q x n v).mpr ⟨hv,hnd⟩,List.mem_toFinset.mpr hy⟩

theorem pathReward_departure_congr (q : A → Site d) (g h : Site d → A → ℝ) (x : Site d) (v : List A)
    (he : ∀ y∈pathDepartures q x v, ∀ i, g y i=h y i) :
    pathReward q g x v=pathReward q h x v := by
  induction v generalizing x with
  | nil => rfl
  | cons i v ih =>
    simp only [pathReward]
    rw [he x (by simp [pathDepartures]) i,ih (x+q i) (fun y hy j => he y (by simp [pathDepartures,hy]) j)]

theorem simpleValue_support_congr (q : A → Site d) (g h : Site d → A → ℝ) (x : Site d) (n : ℕ)
    (he : ∀ y∈simpleSupport q x n, ∀ i, g y i=h y i) :
    simpleValue q g x n=simpleValue q h x n := by
  unfold simpleValue
  congr 1
  funext v
  have hv := (mem_simpleWords q x n v).mp v.property
  exact pathReward_departure_congr q g h x v (fun y hy => he y
    (simpleSupport_contains q x n v hv.1 hv.2 y hy))

def phaseKeys (l : ℕ) (s : Fin d → Fin l) (S : Finset (Site d)) : Finset (Site d) :=
  insert 0 (S.image (cubeIndex l s))

instance phaseKeys_nonempty (l : ℕ) (s : Fin d → Fin l) (S : Finset (Site d)) :
    Nonempty ↥(phaseKeys l s S) := ⟨⟨0,Finset.mem_insert_self _ _⟩⟩

def phaseCore (l w : ℕ) (s : Fin d → Fin l) (S : Finset (Site d))
    (i : ↥(phaseKeys l s S)) : Finset (Site d) := finiteCore l w s S i

theorem phaseCore_disjoint (l w : ℕ) (s : Fin d → Fin l) (S : Finset (Site d)) :
    Pairwise (fun i j : ↥(phaseKeys l s S) => Disjoint (phaseCore l w s S i) (phaseCore l w s S j)) :=
  fun i j h => finiteCore_disjoint l w s S (fun he => h (Subtype.ext he))

theorem phaseCore_reconstruct (l w : ℕ) (s : Fin d → Fin l) (S : Finset (Site d))
    (g : Ω → Site d → A → ℝ) (ω : Ω) {B : ℝ} (hg : ∀ y i, 0≤g ω y i∧g ω y i≤B)
    {x : Site d} (hx : x∈S) (a : A) :
    coreReconstruct B (phaseCore l w s S) (fun i => coreArray (phaseCore l w s S i) g ω) x a=
      cubeMasked l w s (g ω) x a := by
  classical
  by_cases hs : inCubeCore l w s x
  · let k : ↥(phaseKeys l s S) := ⟨cubeIndex l s x,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x,hx,rfl⟩)⟩
    have hk : x∈phaseCore l w s S k := Finset.mem_filter.mpr ⟨hx,hs,rfl⟩
    rw [coreReconstruct_single B _ _ (phaseCore_disjoint l w s S) k hk]
    simp [coreArray,hk,cubeMasked,hs,clampPayment,min_eq_right (hg x a).2,max_eq_right (hg x a).1]
  · have hno (k : ↥(phaseKeys l s S)) : x∉phaseCore l w s S k := fun h => hs (Finset.mem_filter.mp h).2.1
    simp [coreReconstruct,hno,cubeMasked,hs]

theorem cubeMasked_simpleValue_measurable (q : A → Site d) (g : Ω → Site d → A → ℝ)
    (hg : Measurable g) (l w : ℕ) (s : Fin d → Fin l) (c : ℝ) (x : Site d) (n : ℕ) :
    Measurable (fun ω => simpleValue q (fun y a => cubeMasked l w s (g ω) y a-c) x n) := by
  classical
  apply measurable_finiteMax
  intro v
  apply pathReward_measurable
  apply measurable_pi_iff.mpr
  intro y
  apply measurable_pi_iff.mpr
  intro a
  by_cases h : inCubeCore l w s y
  · simpa [cubeMasked,h] using (((measurable_pi_apply a).comp ((measurable_pi_apply y).comp hg))).sub_const c
  · simp [cubeMasked,h]

theorem cubeMasked_simpleValue_tail (q : A → Site d) (g : Ω → Site d → A → ℝ)
    (hg : Measurable g) {B ρ : ℝ} (hB : 0<B) (hpay : ∀ᵐ ω ∂μ, ∀ y i, 0≤g ω y i∧g ω y i≤B)
    (hdep : ∀ S T : Set (Site d), SeparatedBy (fun x y => dist (embed x) (embed y)) ρ S T →
      Indep (restrictionSigma (fun ω x i (_ : Unit) => g ω x i) S)
        (restrictionSigma (fun ω x i (_ : Unit) => g ω x i) T) μ)
    (l w : ℕ) (hl : 0<l) (hr : ρ<(w:ℝ)+1) (s : Fin d → Fin l) (c : ℝ) (hc : 0≤c)
    (x : Site d) (n : ℕ) (hn : 0<n) (hX15 : X15SelfBounding.{0,u} μ)
    (t : ℝ) (ht : 0<t) :
    μ.real {ω | (∫ ω', simpleValue q (fun y a => cubeMasked l w s (g ω') y a-c) x n ∂μ)+t≤
        simpleValue q (fun y a => cubeMasked l w s (g ω) y a-c) x n} ≤
      Real.exp (-(t^2)/(2*(B^2*(l^d:ℕ)*n))) := by
  classical
  let S := simpleSupport q x n
  let K := ↥(phaseKeys l s S)
  let cores := phaseCore l w s S
  have hd := phaseCore_disjoint l w s S
  have hsep (i j : K) (hij : i≠j) (y : Site d) (hy : y∈cores i) (z : Site d) (hz : z∈cores j) :
      (w:ℝ)+1≤dist (embed y) (embed z) := finiteCore_separated l w hl s S
        (fun he => hij (Subtype.ext he)) hy hz
  have h := coreArray_simpleValue_tail q B hB cores hd (l^d) n (by positivity) hn
    (fun i => finiteCore_card l w hl s S i) (fun i => coreArray (cores i) g)
    (fun i => coreArray_measurable g hg (cores i)) (coreArray_independent g _ hr hdep cores hsep)
    c hc x (hX15 K (Site d → A → ℝ)) t ht
  have he : ∀ᵐ ω ∂μ, simpleValue q (fun y a =>
      coreReconstruct B cores (fun i => coreArray (cores i) g ω) y a-c) x n=
      simpleValue q (fun y a => cubeMasked l w s (g ω) y a-c) x n := by
    filter_upwards [hpay] with ω hω
    apply simpleValue_support_congr
    intro y hy a
    rw [phaseCore_reconstruct l w s S g ω hω hy a]
  have hEq := integral_congr_ae he
  rw [hEq] at h
  have hE : {ω | (∫ ω', simpleValue q (fun y a => cubeMasked l w s (g ω') y a-c) x n ∂μ)+t≤
        simpleValue q (fun y a => cubeMasked l w s (g ω) y a-c) x n} =ᵐ[μ]
      {ω | (∫ ω', simpleValue q (fun y a => cubeMasked l w s (g ω') y a-c) x n ∂μ)+t≤
        simpleValue q (fun y a => coreReconstruct B cores (fun i => coreArray (cores i) g ω) y a-c) x n} := by
    filter_upwards [he] with ω hω
    apply propext
    change ((∫ ω', simpleValue q (fun y a => cubeMasked l w s (g ω') y a-c) x n ∂μ)+t≤
        simpleValue q (fun y a => cubeMasked l w s (g ω) y a-c) x n) ↔
      ((∫ ω', simpleValue q (fun y a => cubeMasked l w s (g ω') y a-c) x n ∂μ)+t≤
        simpleValue q (fun y a => coreReconstruct B cores (fun i => coreArray (cores i) g ω) y a-c) x n)
    rw [hω]
  rw [measureReal_congr hE]
  exact h

end
end FiniteRange.Games
