import FiniteRange.Games.Assembly.LineFieldLaw

/-! L1. Realize all integer translations on the canonical field.
Apply the proved finite-range cylinder theorem in dimension one. -/
open MeasureTheory ProbabilityTheory Set
namespace FiniteRange.Games
noncomputable section
variable {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def lineShift (k : ℤ) : PayoffField ℤ I J ≃ᵐ PayoffField ℤ I J where
  toFun f x := f (x+k)
  invFun f x := f (x-k)
  left_inv f := by funext x; simp
  right_inv f := by funext x; simp
  measurable_toFun := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem lineShift_iterate (k : ℤ) (n : ℕ) :
    (lineShift (I:=I) (J:=J) k)^[n] = (lineShift (I:=I) (J:=J) ((n:ℤ)*k) : PayoffField ℤ I J → _) := by
  induction n with
  | zero => funext f x; change f x = f (x+((0:ℕ):ℤ)*k); simp
  | succ n ih =>
    rw [Function.iterate_succ,ih]
    funext f x
    change f (x+(n:ℤ)*k+k)=f (x+((n+1:ℕ):ℤ)*k)
    push_cast
    ring_nf

theorem lineShift_inv_iterate (k : ℤ) (n : ℕ) :
    (lineShift (I:=I) (J:=J) k).symm^[n] = (lineShift (I:=I) (J:=J) (-((n:ℤ)*k)) : PayoffField ℤ I J → _) := by
  rw [show (lineShift (I:=I) (J:=J) k).symm = lineShift (-k) by
    ext f x i j; change f (x-k) i j = f (x+ -k) i j; rw [sub_eq_add_neg]]
  rw [lineShift_iterate,mul_neg]

theorem lineShift_preserving (g : Ω→PayoffField ℤ I J) (hg : Measurable g)
    (hs : Stationary μ g) (k : ℤ) : MeasurePreserving (lineShift k) (μ.map g) (μ.map g) := by
  refine ⟨(lineShift k).measurable,?_⟩
  rw [Measure.map_map (lineShift k).measurable hg]
  exact hs k

theorem site_one_dist (x y : Site 1) : dist (embed x) (embed y) = dist (x 0) (y 0) := by
  rw [EuclideanSpace.dist_eq]
  simp [embed,Real.sqrt_sq_eq_abs,Real.dist_eq,Int.dist_eq]

variable [IsProbabilityMeasure μ] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem lineShift_ergodic (g : Ω→PayoffField ℤ I J) (hg : Measurable g)
    (hs : Stationary μ g) (hd : FiniteRangeDependence dist μ g) (k : ℤ) (hk : k≠0) :
    Ergodic (lineShift k) (μ.map g) := by
  let up := fun f : PayoffField ℤ I J => fun x : Site 1 => f (x 0)
  let down := fun f : PayoffField (Site 1) I J => fun x : ℤ => f (fun _ => x)
  have hu : Measurable up := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hl : Measurable down := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hp : MeasurePreserving down (μ.map (up ∘ g)) (μ.map g) := by
    refine ⟨hl,?_⟩
    rw [Measure.map_map hl (hu.comp hg)]
    rfl
  have hstat : Stationary μ (up ∘ g) := by
    intro z
    have hm : Measurable (fun ω x => g ω (x+z 0)) :=
      measurable_pi_iff.mpr fun _ => (measurable_pi_apply _).comp hg
    have hh := congrArg (Measure.map up) (hs (z 0))
    rw [Measure.map_map hu hm,Measure.map_map hu hg] at hh
    exact hh
  have hdep : FiniteRangeDependence (fun x y => dist (embed x) (embed y)) μ (up ∘ g) :=
    hd.pullback (fun x : Site 1 => x 0) (fun x y => (site_one_dist x y).le)
      (fun _ => id) (fun _ => measurable_id)
  have hz : (fun _ : Fin 1 => k) ≠ 0 := fun he => hk (congrFun he 0)
  exact hp.ergodic_of_ergodic_semiconj
    (canonical_field_shift_ergodic _ (hu.comp hg) hstat hdep _ hz)
    (lineShift k).measurable (fun _ => rfl)

end
end FiniteRange.Games
