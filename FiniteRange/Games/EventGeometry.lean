import FiniteRange.Games.ShortTest
import FiniteRange.Games.AssociationLaw

/-! C3–C4: the crossing events read only finite rectangular bond supports
and are monotone in the downward bond indicators. -/

namespace FiniteRange.Games.Counterexample

noncomputable section

def rectangleBound (left right bottom top : ℤ) : ℤ := |left|+|right|+|bottom|+|top|

def rectangleSites (left right bottom top : ℤ) : Finset PlaneSite :=
  let B := rectangleBound left right bottom top
  ((Finset.Icc (-B) B) ×ˢ (Finset.Icc (-B) B)).filter
    (fun z => left ≤ transverse z ∧ transverse z ≤ right ∧ bottom ≤ height z ∧ height z ≤ top)

theorem mem_rectangleSites {left right bottom top : ℤ} (z : PlaneSite) :
    z ∈ rectangleSites left right bottom top ↔
      left ≤ transverse z ∧ transverse z ≤ right ∧ bottom ≤ height z ∧ height z ≤ top := by
  classical
  unfold rectangleSites
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    obtain ⟨hl,hr,hb,ht⟩ := h
    have hla := neg_le_abs left
    have hra := le_abs_self right
    have hba := neg_le_abs bottom
    have hta := le_abs_self top
    have hl₀ := abs_nonneg left
    have hr₀ := abs_nonneg right
    have hb₀ := abs_nonneg bottom
    have ht₀ := abs_nonneg top
    unfold rectangleBound height transverse at *
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

def rectangleSupport (left right bottom top : ℤ) : Finset (PlaneSite×Bool) :=
  rectangleSites left right bottom top ×ˢ Finset.univ

theorem mem_rectangleSupport {left right bottom top : ℤ} (z : PlaneSite) (i : Bool)
    (h : left ≤ transverse z ∧ transverse z ≤ right ∧ bottom ≤ height z ∧ height z ≤ top) :
    (z,i) ∈ rectangleSupport left right bottom top :=
  Finset.mem_product.mpr ⟨(mem_rectangleSites z).mpr h,Finset.mem_univ _⟩

theorem UpPath.open_of_agree {ω ω' : BondField PlaneSite} {lo hi left right bottom top : ℤ}
    (P : UpPath lo hi) (hP : P.IsOpen ω) (hstrip : P.InStrip left right)
    (hl : bottom ≤ lo) (hh : hi ≤ top)
    (hagree : ∀ a ∈ rectangleSupport left right bottom top, ω a.1 a.2 = ω' a.1 a.2) :
    P.IsOpen ω' := by
  intro t ht ht'
  obtain ⟨i,hstep,hopen⟩ := hP t ht ht'
  refine ⟨i,hstep,?_⟩
  have hh₁ : lo ≤ t+1 := by omega
  have hh₂ : t+1 ≤ hi := by omega
  have hheight := P.height_eq (t+1) hh₁ hh₂
  have ha := mem_rectangleSupport (left := left) (right := right) (bottom := bottom) (top := top)
    (P.pos (t+1)) i
    ⟨(hstrip _ hh₁ hh₂).1,(hstrip _ hh₁ hh₂).2,by omega,by omega⟩
  rwa [hagree (P.pos (t+1),i) ha] at hopen

theorem vertical_readsOnly (left right bottom top : ℤ) :
    ReadsOnly {ω | VerticalCross ω left right bottom top} (rectangleSupport left right bottom top) := by
  intro ω ω' h
  constructor
  · rintro ⟨P,hP,hstrip⟩
    exact ⟨P,P.open_of_agree hP hstrip le_rfl le_rfl h,hstrip⟩
  · rintro ⟨P,hP,hstrip⟩
    exact ⟨P,P.open_of_agree hP hstrip le_rfl le_rfl (fun a ha => (h a ha).symm),hstrip⟩

theorem horizontal_readsOnly (left right bottom top : ℤ) (dir : Bool) :
    ReadsOnly {ω | HorizontalCross ω left right bottom top dir}
      (rectangleSupport left right bottom top) := by
  intro ω ω' h
  constructor
  · rintro ⟨s,t,hs,hst,ht,P,hP,hstrip,hends⟩
    exact ⟨s,t,hs,hst,ht,P,P.open_of_agree hP hstrip hs ht h,hstrip,hends⟩
  · rintro ⟨s,t,hs,hst,ht,P,hP,hstrip,hends⟩
    exact ⟨s,t,hs,hst,ht,P,P.open_of_agree hP hstrip hs ht (fun a ha => (h a ha).symm),hstrip,hends⟩

theorem UpPath.open_mono {ω ω' : BondField PlaneSite} {lo hi : ℤ}
    (P : UpPath lo hi) (hP : P.IsOpen ω) (h : ω ≤ ω') : P.IsOpen ω' := by
  intro t ht ht'
  obtain ⟨i,hi,hopen⟩ := hP t ht ht'
  refine ⟨i,hi,?_⟩
  have hp := h (P.pos (t+1)) i
  rw [hopen] at hp
  cases he : ω' (P.pos (t+1)) i
  · rw [he] at hp
    exact False.elim ((by decide : ¬ (true ≤ false)) hp)
  · rfl

theorem vertical_increasing (left right bottom top : ℤ) :
    IncreasingEvent {ω | VerticalCross ω left right bottom top} := by
  rintro ω ω' h ⟨P,hP,hstrip⟩
  exact ⟨P,P.open_mono hP h,hstrip⟩

theorem horizontal_increasing (left right bottom top : ℤ) (dir : Bool) :
    IncreasingEvent {ω | HorizontalCross ω left right bottom top dir} := by
  rintro ω ω' h ⟨s,t,hs,hst,ht,P,hP,hstrip,hends⟩
  exact ⟨s,t,hs,hst,ht,P,P.open_mono hP h,hstrip,hends⟩

theorem vertical_measurable (left right bottom top : ℤ) :
    MeasurableSet {ω | VerticalCross ω left right bottom top} :=
  finiteSupport_measurable _ (vertical_readsOnly left right bottom top)

theorem horizontal_measurable (left right bottom top : ℤ) (dir : Bool) :
    MeasurableSet {ω | HorizontalCross ω left right bottom top dir} :=
  finiteSupport_measurable _ (horizontal_readsOnly left right bottom top dir)

end
end FiniteRange.Games.Counterexample
