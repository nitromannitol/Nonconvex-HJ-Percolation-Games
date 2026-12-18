import FiniteRange.Games.Assembly.SiteOrder
import FiniteRange.Games.Assembly.LineFieldLaw
import FiniteRange.Games.LayerLocality
import FiniteRange.Games.RayObservation

/-! S4. Include the known order probability in the whole site vector.
No independence between rewards and probabilities at a site is imposed.
The actual site-dependent Bellman totals read only the reachable ball
in this joint field and have the full spatial stationarity law. -/
open MeasureTheory
namespace FiniteRange.Games
noncomputable section
variable {X I J Ω : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable [MeasurableSpace Ω] {μ : Measure Ω}

def orderJointField (g : Ω→PayoffField X I J) (r : Ω→X→ℝ) :
    Ω→PayoffField X (Option I) J :=
  fun ω x i j => match i with
  | none => r ω x
  | some i => g ω x i j

def orderReward (F : PayoffField X (Option I) J) : PayoffField X I J :=
  fun x i j => F x (some i) j

def orderChance (F : PayoffField X (Option I) J) (j₀ : J) : X→ℝ :=
  fun x => F x none j₀

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem orderReward_measurable : Measurable (orderReward : PayoffField X (Option I) J→_) := by
  apply measurable_pi_iff.mpr
  intro x
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  exact (measurable_pi_apply j).comp ((measurable_pi_apply (some i)).comp (measurable_pi_apply x))

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem orderChance_measurable (j₀ : J) :
    Measurable (fun F : PayoffField X (Option I) J => orderChance F j₀) := by
  apply measurable_pi_iff.mpr
  intro x
  exact (measurable_pi_apply j₀).comp ((measurable_pi_apply none).comp (measurable_pi_apply x))

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem orderJoint_marginal_range {d : X→X→ℝ}
    (g : Ω→PayoffField X I J) (r : Ω→X→ℝ)
    (h : FiniteRangeDependence d μ (orderJointField g r)) :
    FiniteRangeDependence d μ g := by
  exact h.pullback id (fun _ _ => le_rfl) (fun _ f i j => f (some i) j)
    (fun _ => measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (measurable_pi_apply j).comp (measurable_pi_apply (some i)))

variable [AddCommGroup X]

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem orderJoint_marginal_stationary (g : Ω→PayoffField X I J) (r : Ω→X→ℝ)
    (hm : Measurable (orderJointField g r))
    (hs : Stationary μ (orderJointField g r)) : Stationary μ g := by
  intro z
  let F := orderJointField g r
  have hshift : Measurable (fun ω x => F ω (x+z)) := measurable_pi_iff.mpr fun x =>
    (measurable_pi_apply (x+z)).comp hm
  have he : (fun ω x => g ω (x+z))=orderReward ∘ (fun ω x => F ω (x+z)) := rfl
  have he' : g=orderReward ∘ F := rfl
  rw [he,he',← Measure.map_map orderReward_measurable hshift,
    ← Measure.map_map orderReward_measurable hm,hs z]

theorem siteTotal_shift (q : I→J→X) (g : PayoffField X I J) (r : X→ℝ)
    (n : ℕ) (x z : X) :
    (latticeGame q (fun y => g (y+z))).siteTotal (fun y => r (y+z)) n x=
      (latticeGame q g).siteTotal r n (x+z) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have he (rule : Rule) :
        (latticeGame q (fun y => g (y+z))).bellman rule 1 1
          ((latticeGame q (fun y => g (y+z))).siteTotal (fun y => r (y+z)) n) x=
        (latticeGame q g).bellman rule 1 1 ((latticeGame q g).siteTotal r n) (x+z) := by
      unfold Game.bellman
      congr 1
      funext i j
      change 1*g (x+z) i j+1*(latticeGame q (fun y => g (y+z))).siteTotal (fun y => r (y+z)) n (x+q i j)=
        1*g (x+z) i j+1*(latticeGame q g).siteTotal r n (x+z+q i j)
      rw [ih,show (x+q i j)+z=x+z+q i j by abel]
    simp only [Game.siteTotal,Game.siteT,Game.siteBellman,he]

theorem siteTotal_measurable (q : I→J→X) (F : Ω→PayoffField X (Option I) J)
    (hF : Measurable F) (j₀ : J) (n : ℕ) (x : X) :
    Measurable (fun ω => (latticeGame q (orderReward (F ω))).siteTotal (orderChance (F ω) j₀) n x) := by
  induction n generalizing x with
  | zero => exact measurable_const
  | succ n ih =>
    have read (i : Option I) (j : J) : Measurable (fun ω => F ω x i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp ((measurable_pi_apply x).comp hF))
    have he (rule : Rule) : Measurable (fun ω => (latticeGame q (orderReward (F ω))).bellman rule 1 1
      ((latticeGame q (orderReward (F ω))).siteTotal (orderChance (F ω) j₀) n) x) := by
      apply measurable_matrixValue
      intro i j
      exact (measurable_const.mul (read (some i) j)).add (measurable_const.mul (ih (x+q i j)))
    exact ((read none j₀).mul (he .maxFirst)).add
      ((measurable_const.sub (read none j₀)).mul (he .minFirst))

theorem siteTotal_joint_stationary (q : I→J→X) (F : Ω→PayoffField X (Option I) J)
    (hm : Measurable F) (hs : Stationary μ F) (j₀ : J) (n : ℕ) (x z : X) :
    Measure.map (fun ω => (latticeGame q (orderReward (F ω))).siteTotal (orderChance (F ω) j₀) n (x+z)) μ=
    Measure.map (fun ω => (latticeGame q (orderReward (F ω))).siteTotal (orderChance (F ω) j₀) n x) μ := by
  let L : PayoffField X (Option I) J→ℝ := fun f =>
    (latticeGame q (orderReward f)).siteTotal (orderChance f j₀) n x
  have hL : Measurable L := siteTotal_measurable q id measurable_id j₀ n x
  have hshift : Measurable (fun ω y => F ω (y+z)) := measurable_pi_iff.mpr fun y =>
    (measurable_pi_apply (y+z)).comp hm
  have he : (fun ω => (latticeGame q (orderReward (F ω))).siteTotal
      (orderChance (F ω) j₀) n (x+z)) = L ∘ (fun ω y => F ω (y+z)) := by
    funext ω
    exact (siteTotal_shift q (orderReward (F ω)) (orderChance (F ω) j₀) n x z).symm
  rw [he,← Measure.map_map hL hshift,hs z,Measure.map_map hL hm]
  rfl

variable {d : ℕ}

omit [MeasurableSpace Ω] in
theorem siteTotal_restriction_measurable (q : I→J→Site d)
    (F : Ω→PayoffField (Site d) (Option I) J) (j₀ : J)
    {D : ℝ} (hD : 0≤D) (hm : ∀ i j, ‖embed (q i j)‖≤D) (n : ℕ) (x : Site d) :
    Measurable[restrictionSigma F {y | dist (embed y) (embed x)≤D*n}]
      (fun ω => (latticeGame q (orderReward (F ω))).siteTotal (orderChance (F ω) j₀) n x) := by
  induction n generalizing x with
  | zero => exact measurable_const
  | succ n ih =>
    let S : Set (Site d) := {y | dist (embed y) (embed x)≤D*(n+1:ℕ)}
    letI : MeasurableSpace Ω := restrictionSigma F S
    have hmem : x∈S := by dsimp [S]; simp; positivity
    have read : Measurable[restrictionSigma F S] (fun ω => F ω x) :=
      measurable_iff_comap_le.mpr
        (le_iSup (fun y : S => MeasurableSpace.comap (fun ω => F ω y) inferInstance) ⟨x,hmem⟩)
    have hread (i : Option I) (j : J) : Measurable[restrictionSigma F S] (fun ω => F ω x i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp read)
    have hsubset (i : I) (j : J) :
        {y | dist (embed y) (embed (x+q i j))≤D*n}⊆S := by
      intro y hy
      change dist (embed y) (embed (x+q i j)) ≤ D*n at hy
      have ht := dist_triangle (embed y) (embed (x+q i j)) (embed x)
      have hstep : dist (embed (x+q i j)) (embed x)≤D := by
        rw [embed_add,dist_eq_norm,add_sub_cancel_left]; exact hm i j
      change dist (embed y) (embed x)≤D*((n+1:ℕ):ℝ)
      push_cast
      exact le_trans ht (by linarith only [hy,hstep])
    have hnext (i : I) (j : J) : Measurable[restrictionSigma F S]
        (fun ω => (latticeGame q (orderReward (F ω))).siteTotal (orderChance (F ω) j₀) n (x+q i j)) :=
      (ih (x+q i j)).mono (restrictionSigma_subset F (hsubset i j)) le_rfl
    have he (rule : Rule) : Measurable[restrictionSigma F S]
        (fun ω => (latticeGame q (orderReward (F ω))).bellman rule 1 1
          ((latticeGame q (orderReward (F ω))).siteTotal (orderChance (F ω) j₀) n) x) := by
      apply measurable_matrixValue
      intro i j
      exact (measurable_const.mul (hread (some i) j)).add (measurable_const.mul (hnext i j))
    exact ((hread none j₀).mul (he .maxFirst)).add
      ((measurable_const.sub (hread none j₀)).mul (he .minFirst))

end
end FiniteRange.Games
