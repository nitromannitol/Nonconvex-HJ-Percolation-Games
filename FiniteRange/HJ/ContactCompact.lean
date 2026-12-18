import FiniteRange.HJ.LocalContact
import FiniteRange.HJ.RestrictionMeasurability
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section

namespace FiniteRange.HJ

open Set Metric
open scoped NNReal BoundedContinuousFunction

variable {d : ℕ}

/-- A witness is tested only on the closed spatial ball. -/
abbrev NormBall (d : ℕ) (R : ℝ) := {x : Space d // ‖x‖ ≤ R}

instance normBallCompact (d : ℕ) (R : ℝ) : CompactSpace (NormBall d R) := by
  have he : {x : Space d | ‖x‖ ≤ R} = Metric.closedBall 0 R := by
    ext x
    simp [Metric.mem_closedBall]
  have hc : IsCompact {x : Space d | ‖x‖ ≤ R} := by
    rw [he]
    exact isCompact_closedBall _ _
  exact isCompact_iff_compactSpace.mp hc

def normBallZero {R : ℝ} (hR : 0 ≤ R) : NormBall d R := ⟨0, by simpa using hR⟩

/-- Normalized Lipschitz witnesses as bounded continuous maps on the
compact observation ball. -/
def WitnessSet (P R : ℝ) (hR : 0 ≤ R) : Set (NormBall d R →ᵇ ℝ) :=
  {f | f (normBallZero hR) = 0 ∧ ∀ x y, dist (f x) (f y) ≤ P*dist x y}

theorem witnessSet_compact {P R : ℝ} (hP : 0 ≤ P) (hR : 0 ≤ R) :
    IsCompact (WitnessSet (d := d) P R hR) := by
  let W := WitnessSet (d := d) P R hR
  have hclosed : IsClosed W := by
    have he : W = {f : NormBall d R →ᵇ ℝ | f (normBallZero hR) = 0} ∩
        ⋂ x : NormBall d R, ⋂ y : NormBall d R,
          {f | dist (f x) (f y) ≤ P*dist x y} := by
      ext f
      simp [W, WitnessSet]
    rw [he]
    apply IsClosed.inter (isClosed_eq (continuous_eval_const _) continuous_const)
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((continuous_eval_const x).dist (continuous_eval_const y)) continuous_const
  apply BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc (-(P*R)) (P*R))
    isCompact_Icc W hclosed
  · intro f x hf
    have h := (show f (normBallZero hR) = 0 from hf.1)
    have hb := hf.2 x (normBallZero hR)
    rw [h, Real.dist_eq, sub_zero] at hb
    have hdist : dist x (normBallZero hR) ≤ R := by
      change dist (x : Space d) 0 ≤ R
      simpa using x.property
    exact abs_le.mp (hb.trans (mul_le_mul_of_nonneg_left hdist hP))
  · have hlip : ∀ f : W, LipschitzWith (⟨P,hP⟩ : ℝ≥0) (f.val : NormBall d R → ℝ) := by
      intro f
      rw [lipschitzWith_iff_dist_le_mul]
      exact f.property.2
    exact (LipschitzWith.uniformEquicontinuous (fun f : W => (f.val : NormBall d R → ℝ))
      ⟨P,hP⟩ hlip).equicontinuous

set_option maxHeartbeats 1000000 in
/-- The field-to-contact event is closed in any field parameter space
provided the local affine observation is continuous jointly with its
center. The witness space and every local test ball are compact. -/
theorem contact_centers_closed {Z : Type*} [TopologicalSpace Z]
    (b : Z → ℝ → Space d → Space d → ℝ)
    {P R M v c : ℝ} (hP : 0 ≤ P) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (q a : Space d)
    (hb : ∀ (ξ : Space d) (h : ℝ) (z : Space d), ‖ξ‖ ≤ P → 0 < h →
      ‖z‖+M*h ≤ R →
      Continuous (fun zz : Z × NormBall d R => b zz.1 h (a+(zz.2 : Space d)+z) ξ)) :
    IsClosed {f : Z | ∃ y : Space d, ‖y-a‖ ≤ R ∧ ContactAt (b f) M P R v c q y} := by
  let W := WitnessSet (d := d) P R hR
  letI : CompactSpace W := isCompact_iff_compactSpace.mp (witnessSet_compact (d := d) hP hR)
  let B := NormBall d R × W
  let A : Set (Z × B) := {s | ∀ z : NormBall d R,
    plane q z-v*‖(z : Space d)‖ ≤ s.2.2.val z}
  let Test : Type := {z : Space d × ℝ × Space d //
    ‖z.1‖ ≤ P ∧ 0 < z.2.1 ∧ ‖z.2.2‖+M*z.2.1 ≤ R}
  let E : Test → Set (Z × B) := fun τ =>
    {s | ∃ k : NormBall d (M*τ.val.2.1),
      let z : NormBall d R := ⟨τ.val.2.2, by
        have hp := τ.property.2.1
        have h := τ.property.2.2
        linarith [mul_nonneg hM hp.le]⟩
      let zk : NormBall d R := ⟨(z : Space d)+(k : Space d),
        (norm_add_le _ _).trans (by have hk := k.property; linarith [τ.property.2.2])⟩
      s.2.2.val zk-s.2.2.val z-plane τ.val.1 k ≤
        τ.val.2.1*(b s.1 τ.val.2.1 (a+(s.2.1 : Space d)+(z : Space d)) τ.val.1-c)}
  have hA : IsClosed A := by
    have he : A = ⋂ z : NormBall d R, {s : Z × B |
        plane q z-v*‖(z : Space d)‖ ≤ s.2.2.val z} := by
      ext s
      simp [A]
    rw [he]
    apply isClosed_iInter
    intro z
    exact isClosed_le continuous_const
      ((continuous_eval_const z).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  have hE : ∀ τ, IsClosed (E τ) := by
    intro τ
    let ξ := τ.val.1
    let h := τ.val.2.1
    let z : NormBall d R := ⟨τ.val.2.2, by
      have ht := τ.property.2.1
      linarith [τ.property.2.2, mul_nonneg hM ht.le]⟩
    let K := NormBall d (M*h)
    let zk : K → NormBall d R := fun k =>
      ⟨(z : Space d)+(k : Space d),
        (norm_add_le _ _).trans (by have hk := k.property; linarith [τ.property.2.2])⟩
    let F : Set ((Z × B) × K) := {s |
      s.1.2.2.val (zk s.2)-s.1.2.2.val z-plane ξ s.2 ≤
        h*(b s.1.1 h (a+(s.1.2.1 : Space d)+(z : Space d)) ξ-c)}
    have hzk : Continuous zk := (continuous_const.add continuous_subtype_val).subtype_mk _
    have hev : Continuous (fun s : (Z × B) × K => s.1.2.2.val (zk s.2)) :=
      continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk
          (hzk.comp continuous_snd))
    have heval : Continuous (fun s : (Z × B) × K => s.1.2.2.val z) :=
      (continuous_eval_const z).comp
        (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
    have hplane : Continuous (fun s : (Z × B) × K => plane ξ s.2) :=
      (plane_lipschitz (p := ξ) le_rfl |> spatialLipschitz_uniformContinuous (norm_nonneg ξ)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)
    have hmap : Continuous (fun s : (Z × B) × K => (s.1.1,s.1.2.1)) :=
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_fst))
    have hb' := (hb ξ h z τ.property.1 τ.property.2.1 τ.property.2.2).comp hmap
    have hF : IsClosed F := isClosed_le ((hev.sub heval).sub hplane)
      (continuous_const.mul (hb'.sub continuous_const))
    have he : E τ = Prod.fst '' F := by
      ext s
      constructor
      · rintro ⟨k,hk⟩
        exact ⟨(s,k),hk,rfl⟩
      · rintro ⟨⟨s',k⟩,hk,rfl⟩
        exact ⟨k,hk⟩
    rw [he]
    exact isClosedMap_fst_of_compactSpace _ hF
  let C := A ∩ ⋂ τ : Test, E τ
  have hC : IsClosed C := hA.inter (isClosed_iInter hE)
  have hproj : IsClosed (Prod.fst '' C) := isClosedMap_fst_of_compactSpace _ hC
  have heq : {f : Z | ∃ y : Space d, ‖y-a‖ ≤ R ∧ ContactAt (b f) M P R v c q y} =
      Prod.fst '' C := by
    ext f
    constructor
    · rintro ⟨y,hy,w,hw0,hLw,hbase,htest⟩
      have hc : Continuous (fun z : NormBall d R => w z) := by
        have hLip : LipschitzWith (⟨P,hP⟩ : ℝ≥0) (fun z : NormBall d R => w z) := by
          rw [lipschitzWith_iff_dist_le_mul]
          intro z z'
          change dist (w z) (w z') ≤ P*dist (z : Space d) (z' : Space d)
          rw [Real.dist_eq, dist_eq_norm]
          exact hLw z z' z.property z'.property
        exact hLip.continuous
      let w' : NormBall d R →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
        ⟨fun z => w z, hc⟩
      have hw' : w' ∈ W := by
        refine ⟨hw0, ?_⟩
        intro z z'
        change dist (w z) (w z') ≤ P*dist (z : Space d) (z' : Space d)
        rw [Real.dist_eq, dist_eq_norm]
        exact hLw z z' z.property z'.property
      let s : Z × B := (f, (⟨y-a,hy⟩, ⟨w',hw'⟩))
      refine ⟨s, ⟨?_, ?_⟩, rfl⟩
      · intro z
        exact hbase z z.property
      · apply mem_iInter.mpr
        intro τ
        obtain ⟨k,hk,hh⟩ := htest τ.val.1 τ.val.2.1 τ.val.2.2
          τ.property.1 τ.property.2.1 τ.property.2.2
        refine ⟨⟨k,hk⟩, ?_⟩
        change w (τ.val.2.2+k)-w τ.val.2.2-plane τ.val.1 k ≤
          τ.val.2.1*(b f τ.val.2.1 (a+(y-a)+τ.val.2.2) τ.val.1-c)
        rw [show a+(y-a) = y by abel]
        exact hh
    · rintro ⟨⟨f',y,w'⟩,hs,rfl⟩
      let w : Space d → ℝ := fun x => if hx : ‖x‖ ≤ R then w'.val ⟨x,hx⟩ else 0
      have hval : ∀ x : NormBall d R, w x = w'.val x := by
        intro x
        exact dif_pos x.property
      refine ⟨a+(y : Space d), ?_, w, ?_, ?_, ?_, ?_⟩
      · rw [add_sub_cancel_left]
        exact y.property
      · exact (hval (normBallZero hR)).trans w'.property.1
      · intro x z hx hz
        have hh := w'.property.2 ⟨x,hx⟩ ⟨z,hz⟩
        change dist (w'.val ⟨x,hx⟩) (w'.val ⟨z,hz⟩) ≤ P*dist x z at hh
        rw [Real.dist_eq, dist_eq_norm] at hh
        rw [hval ⟨x,hx⟩,hval ⟨z,hz⟩]
        exact hh
      · intro z hz
        have hh := hs.1 ⟨z,hz⟩
        change plane q z-v*‖z‖ ≤ w'.val ⟨z,hz⟩ at hh
        rw [hval ⟨z,hz⟩]
        exact hh
      · intro ξ h z hξ hh hz
        let τ : Test := ⟨(ξ,h,z),hξ,hh,hz⟩
        have ht := mem_iInter.mp hs.2 τ
        obtain ⟨k,hk⟩ := ht
        have hzR : ‖z‖ ≤ R := by linarith [mul_nonneg hM hh.le]
        have hzkR : ‖z+(k : Space d)‖ ≤ R :=
          (norm_add_le _ _).trans (by have hk' := k.property; linarith)
        refine ⟨k,k.property,?_⟩
        change w'.val ⟨z+(k : Space d),hzkR⟩ - w'.val ⟨z,hzR⟩ -
          plane ξ k ≤ h*(b f' h (a+(y : Space d)+z) ξ-c) at hk
        rw [hval ⟨z+(k : Space d),hzkR⟩,hval ⟨z,hzR⟩]
        exact hk
  rw [heq]
  exact hproj

end FiniteRange.HJ
