import FiniteRange.Games.RetainedMarks
import FiniteRange.Games.SeparatedRegions
import FiniteRange.Games.MeanComparison

/-! O4. The union over deterministic displacement lists and separated
subsets controls marked record departures simultaneously for every
possible path in the field. -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace FiniteRange.Games
noncomputable section

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype A] [Nonempty A] {d : ℕ}

def blockDisplacementSet (d D l : ℕ) : Finset (Site d) :=
  (latticeBall_finite (0:Site d) (D*l)).toFinset

def blockDeparture {B : ℕ} (x : Site d) (ds : Fin B→Site d) : ℕ→Site d
  | 0 => x
  | n+1 => blockDeparture x ds n+(if h : n<B then ds ⟨n,h⟩ else 0)

theorem blockDeparture_representation (z : ℕ→Site d) (D l B : ℕ)
    (hz : ∀ n<B, dist (embed (z (n+1))) (embed (z n))≤D*l) :
    ∃ ds : Fin B→↥(blockDisplacementSet d D l),
      ∀ n≤B, blockDeparture (z 0) (fun i => (ds i).val) n=z n := by
  let ds : Fin B→↥(blockDisplacementSet d D l) := fun i => ⟨z (i.val+1)-z i.val,
    (latticeBall_finite (0:Site d) ((D:ℝ)*l)).mem_toFinset.mpr (by
      have he : embed (z (i.val+1)-z i.val)=embed (z (i.val+1))-embed (z i.val) := by
        apply eq_sub_iff_add_eq.mpr
        rw [← embed_add,sub_add_cancel]
      change dist (embed (z (i.val+1)-z i.val)) (embed (0:Site d))≤(D:ℝ)*l
      rw [he,embed_zero,dist_zero_right,← dist_eq_norm]
      exact hz i.val i.isLt)⟩
  refine ⟨ds,?_⟩
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [blockDeparture,dif_pos (show n<B by omega),ih (by omega)]
    change z n+(z (n+1)-z n)=z (n+1)
    abel

theorem separated_marks_product (g : Ω→PayoffField (Site d) A Unit) {ρ R r : ℝ}
    (hr : 0<r) (hρ : ρ<r) (hdep : ∀ S T : Set (Site d), SeparatedBy (fun x y => dist (embed x) (embed y)) ρ S T →
      Indep (restrictionSigma g S) (restrictionSigma g T) μ)
    {I : Type*} (T : Finset I) (z : I→Site d) (mark : Site d→Set Ω)
    (hm : ∀ x, MeasurableSet[restrictionSigma g {y | dist (embed y) (embed x)≤R}] (mark x))
    (hsep : ∀ i∈T, ∀ j∈T, i≠j → 2*R+r≤dist (embed (z i)) (embed (z j)))
    {s : ℝ} (hs : 0≤s) (hp : ∀ x, μ.real (mark x)≤s) :
    μ.real (⋂ i∈T,mark (z i))≤s^T.card := by
  let regions := fun i : ↥T => {y : Site d | dist (embed y) (embed (z i.val))≤R}
  have hind := separated_regions_independent g (fun x y => dist (embed x) (embed y)) hρ hdep regions
    (by
      intro i j hij x hx y hy
      have hh := hsep i.val i.property j.val j.property (fun he => hij (Subtype.ext he))
      have ht := dist_triangle (embed (z i.val)) (embed x) (embed (z j.val))
      have ht' := dist_triangle (embed x) (embed y) (embed (z j.val))
      rw [dist_comm (embed (z i.val)) (embed x)] at ht
      change dist (embed x) (embed (z i.val))≤R at hx
      change dist (embed y) (embed (z j.val))≤R at hy
      linarith only [hh,ht,ht',hx,hy])
  have h := (iIndep_iff _ _).mp hind Finset.univ (f := fun i : ↥T => mark (z i.val)) (fun i _ => hm (z i.val))
  have he : (⋂ i : ↥T, mark (z i.val))=⋂ i∈T,mark (z i) := by ext ω; simp
  rw [show (⋂ i∈(Finset.univ : Finset ↥T),mark (z i.val))=⋂ i : ↥T,mark (z i.val) by simp,he] at h
  rw [measureReal_def,h,ENNReal.toReal_prod]
  calc
    _≤∏ i : ↥T,s := Finset.prod_le_prod (fun i _ => measureReal_nonneg (μ:=μ)) (fun i _ => hp (z i.val))
    _=s^T.card := by simp

theorem marked_departure_union_bound (g : Ω→PayoffField (Site d) A Unit) {ρ r : ℝ}
    (hr : 0<r) (hρ : ρ<r) (hdep : ∀ S T : Set (Site d), SeparatedBy (fun x y => dist (embed x) (embed y)) ρ S T →
      Indep (restrictionSigma g S) (restrictionSigma g T) μ)
    (D l B : ℕ) (x : Site d) (mark : Site d→Set Ω)
    (hm : ∀ x, MeasurableSet[restrictionSigma g {y | dist (embed y) (embed x)≤D*l}] (mark x))
    {c θ : ℝ} (hc : 0<c) (hθ : 0<θ) (K : ℕ) (hK : 0<K)
    (hp : ∀ x, μ.real (mark x)≤Real.exp (-c*l)) :
    ∃ E : Set Ω, μ.real E≤((2*D*l+1:ℝ)^d*2)^B*Real.exp (-c*l*θ*B/K) ∧
      ∀ ω∉E, ∀ z : ℕ→Site d, z 0=x →
        (∀ n<B, dist (embed (z (n+1))) (embed (z n))≤D*l) →
        ∀ T : Finset (Fin B),
          (∀ i∈T, ∀ j∈T, i≠j → 2*D*l+r≤dist (embed (z i.val)) (embed (z j.val))) →
          (∀ i∈T, ω∈mark (z i.val)) → (K:ℝ)*T.card<θ*B := by
  let S := blockDisplacementSet d D l
  let L := Fin B→↥S
  let z := fun ds : L => blockDeparture x (fun i => (ds i).val)
  let qualifies := fun (ds : L) (T : Finset (Fin B)) =>
    θ*(B:ℝ)≤(K:ℝ)*T.card ∧ ∀ i∈T,∀ j∈T, i≠j →
      2*(D:ℝ)*l+r≤dist (embed (z ds i.val)) (embed (z ds j.val))
  let E := fun (ds : L) (T : Finset (Fin B)) =>
    if qualifies ds T then ⋂ i∈T,mark (z ds i.val) else ∅
  have hE (ds : L) (T : Finset (Fin B)) : μ.real (E ds T)≤Real.exp (-c*l*θ*B/K) := by
    by_cases hq : qualifies ds T
    · rw [show E ds T=⋂ i∈T,mark (z ds i.val) by simp [E,hq]]
      apply (separated_marks_product g hr hρ hdep T (fun i => z ds i.val) mark hm (by
        intro i hi j hj hij
        have h := hq.2 i hi j hj hij
        convert h using 1 <;> ring) (Real.exp_pos _).le hp).trans
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      have hh : θ*B/K≤(T.card:ℝ) := (div_le_iff₀ (by exact_mod_cast hK)).mpr (by simpa [mul_comm] using hq.1)
      calc
        _≤(θ*B/K)*(-c*l) := mul_le_mul_of_nonpos_right hh (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Nat.cast_nonneg _))
        _=_ := by ring
    · simp [E,hq,Real.exp_nonneg]
  refine ⟨⋃ ds : L,⋃ T : Finset (Fin B),E ds T,?_,?_⟩
  · have hS : Fintype.card ↥S≤(2*D*l+1)^d := by
      rw [Fintype.card_coe]
      exact latticeBall_card_bound _ _ _
    have hcard : (Fintype.card L:ℝ)≤((2*D*l+1:ℝ)^d)^B := by
      dsimp [L]
      rw [Fintype.card_fun,Fintype.card_fin]
      push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hS) _
    calc
      _≤∑ ds : L,μ.real (⋃ T : Finset (Fin B),E ds T) := measureReal_iUnion_fintype_le _
      _≤∑ _ds : L,∑ _T : Finset (Fin B),Real.exp (-c*l*θ*B/K) :=
        Finset.sum_le_sum fun ds _ => (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun T _ => hE ds T)
      _=(Fintype.card L:ℝ)*2^B*Real.exp (-c*l*θ*B/K) := by simp [Fintype.card_finset,nsmul_eq_mul]; ring
      _≤_ := by rw [mul_pow]; gcongr
  · intro ω hω path hx hstep T hsep hmark
    obtain ⟨ds,hds⟩ := blockDeparture_representation path D l B hstep
    have he (i : Fin B) : z ds i.val=path i.val := by
      dsimp [z]
      rw [← hx]
      exact hds i.val i.isLt.le
    by_contra! hsize
    have hq : qualifies ds T := ⟨hsize,fun i hi j hj hij => by
      rw [he,he]
      exact hsep i hi j hj hij⟩
    apply hω
    refine mem_iUnion.mpr ⟨ds,mem_iUnion.mpr ⟨T,?_⟩⟩
    rw [show E ds T=⋂ i∈T,mark (z ds i.val) by simp [E,hq]]
    exact mem_iInter.mpr fun i => mem_iInter.mpr fun hi => by rw [he]; exact hmark i hi

end
end FiniteRange.Games
