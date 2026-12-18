import FiniteRange.Games.LayerLocality
import FiniteRange.Games.Assembly.Translate
import FiniteRange.Games.ContactStationary

/-! H2, H4. Translation of tests and measurability in their actual
finite-range supports on one move-group translate. -/
open MeasureTheory ProbabilityTheory
namespace FiniteRange.Games.TranslateModel
noncomputable section
variable {X I J Ω : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ} (m : TranslateModel X I J μ d)
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem mean_restrict (p : X →+ ℝ) (n : ℕ) (x : X) (S : Set X)
    (hs : ∀ y, dist y x ≤ m.D*n → y ∈ S) :
    @Measurable Ω ℝ (restrictionSigma m.g S) _ (m.mean p n x) := by
  classical
  have he : m.mean p n x = (fun f => ((latticeGame m.moves (zeroOutside S f)).tilt p).average
      m.rule n x) ∘ restrictField m.g S := by
    funext ω
    apply m.mean_local
    intro y hy
    simp [zeroOutside,hs y hy,restrictField]
  rw [he,restrictionSigma_comap]
  exact (m.mean_measurable _ (zeroOutside_measurable S) p n x).comp
    (measurable_iff_comap_le.mpr le_rfl)

def hit (p : X →+ ℝ) (n : ℕ) (R : ℝ) (B : Set ℝ) (z : X) :=
  {ω | ∃ x, dist x z ≤ R ∧ m.mean p n x ω ∈ B}

theorem hit_law (p : X →+ ℝ) (n : ℕ) (R : ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) (z : X) :
    μ.real (m.hit p n R B z) = μ.real (m.hit p n R B 0) := by
  refine m.law (fun f y => ∃ x, dist x y ≤ R ∧
    ((latticeGame m.moves f).tilt p).average m.rule n x ∈ B) ?_ ?_ z
  · have h := m.finite 0 R
    have hu := h.measurableSet_biUnion
      (f := fun x => {f | ((latticeGame m.moves f).tilt p).average m.rule n x ∈ B})
      (fun x _ => m.mean_measurable id measurable_id p n x hB)
    convert hu using 1
    ext f
    simp
  · intro f y
    simp only [m.mean_shift]
    constructor
    · rintro ⟨x,hx,hv⟩
      exact ⟨x+y,by simpa only [zero_add] using (m.shift x 0 y).le.trans hx,hv⟩
    · rintro ⟨x,hx,hv⟩
      exact ⟨x-y,by rw [← m.shift (x-y) 0 y,sub_add_cancel,zero_add]; exact hx,
        by rwa [sub_add_cancel]⟩

def contact (p q : X →+ ℝ) (v c R : ℝ) (z : X) :=
  {ω | (m.game ω).contactEvent m.rule m.D p q v c R z}

theorem contact_local {A : Type*} (g : A → PayoffField X I J)
    (p q : X →+ ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hlin : ∀ x y, q x-p x-(q y-p y) ≤ v*dist x y)
    (c : ℝ) {R : ℝ} (hR : 0 ≤ R) (z : X) :
    MeasurableSet[restrictionSigma g {x | dist x z ≤ 2*R}]
      {ω | (latticeGame m.moves (g ω)).contactEvent m.rule m.D p q v c R z} := by
  classical
  let centers := (m.finite z R).toFinset
  let support := (m.finite z (2*R)).toFinset
  have he : (support : Set X) = {x | dist x z ≤ 2*R} := (m.finite z (2*R)).coe_toFinset
  rw [← he]
  refine contactEvent_measurable_restriction (fun x i j => x+m.moves i j) g m.rule
    m.pos.le m.jump p q v c R (-(2*v*R)) hR (neg_nonpos.mpr (by positivity))
    z centers support (fun x => (m.finite z R).mem_toFinset)
    (fun x => (m.finite z (2*R)).mem_toFinset) ?_
  intro y _ x hx
  have h := hlin y x
  rw [dist_comm] at h
  constructor <;> linarith [hlin x y,mul_le_mul_of_nonneg_left hx hv]

theorem contact_law (p q : X →+ ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hlin : ∀ x y, q x-p x-(q y-p y) ≤ v*dist x y)
    (c : ℝ) {R : ℝ} (hR : 0 ≤ R) (z : X) :
    μ.real (m.contact p q v c R z) = μ.real (m.contact p q v c R 0) := by
  refine m.law (fun f y => (latticeGame m.moves f).contactEvent m.rule m.D p q v c R y)
    ?_ ?_ z
  · exact (restrictionSigma_le_ambient id measurable_id _) _
      (m.contact_local id p q hv hlin c hR 0)
  · intro f y
    simpa only [zero_add] using contactEvent_translate m.moves f m.shift m.rule m.D p q v c R 0 y

end
end FiniteRange.Games.TranslateModel
