import FiniteRange.Games.SimplePathValue

/-! O2/X15: deleting the payments on disjoint cores gives a weak
self-bounding estimate for the actual simple-path maximum. The same
maximizing path measures every individual deletion loss. -/

namespace FiniteRange.Games

noncomputable section

variable {X A K : Type*} [AddCommGroup X] [DecidableEq X] [Fintype A] [Nonempty A] [Fintype K]

def pathDepartures (q : A → X) (x : X) : List A → List X
  | [] => []
  | a::w => x::pathDepartures q (x+q a) w

theorem pathDepartures_length (q : A → X) (x : X) (w : List A) :
    (pathDepartures q x w).length=w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => simp [pathDepartures,ih]

theorem pathDepartures_sublist (q : A → X) (x : X) (w : List A) :
    (pathDepartures q x w).Sublist (pathVertices q x w) := by
  induction w generalizing x with
  | nil => exact List.nil_sublist _
  | cons a w ih => exact (ih (x+q a)).cons₂ _

def coreVisits (q : A → X) (x : X) (w : List A) (S : Finset X) : ℕ :=
  ((pathDepartures q x w).filter (fun y => y∈S)).length

theorem coreVisits_le_card (q : A → X) (x : X) (w : List A) (S : Finset X)
    (hs : (pathVertices q x w).Nodup) : coreVisits q x w S≤S.card := by
  have hnd := (hs.sublist (pathDepartures_sublist q x w)).filter (fun y => y∈S)
  let L := (pathDepartures q x w).filter (fun y => y∈S)
  have hsub : L.toFinset⊆S := by
    intro y hy
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hy)).2
  unfold coreVisits
  exact (List.toFinset_card_of_nodup hnd).symm.le.trans (Finset.card_le_card hsub)

theorem coreVisits_sum_le (q : A → X) (x : X) (w : List A) (cores : K → Finset X)
    (hd : Pairwise (fun i j => Disjoint (cores i) (cores j))) : ∑ i, coreVisits q x w (cores i)≤w.length := by
  classical
  induction w generalizing x with
  | nil => simp [coreVisits,pathDepartures]
  | cons a w ih =>
    have he (i : K) : coreVisits q x (a::w) (cores i)=
        (if x∈cores i then 1 else 0)+coreVisits q (x+q a) w (cores i) := by
      unfold coreVisits
      simp only [pathDepartures,List.filter_cons]
      split <;> simp_all [Nat.add_comm]
    simp_rw [he,Finset.sum_add_distrib,List.length_cons]
    have h₁ : ∑ i : K, (if x∈cores i then 1 else 0)≤1 := by
      by_cases hx : ∃ i, x∈cores i
      · obtain ⟨i,hi⟩ := hx
        have hno (j : K) (hj : j≠i) : x∉cores j := fun h => (Finset.disjoint_left.mp (hd hj)) h hi
        rw [Finset.sum_eq_single i (fun j _ hj => if_neg (hno j hj)) (by simp),if_pos hi]
      · simp [not_exists.mp hx]
    have h₀ := ih (x+q a)
    omega

def deleteCore (g : X → A → ℝ) (S : Finset X) : X → A → ℝ :=
  fun x a => if x∈S then 0 else g x a

theorem path_core_deletion (q : A → X) (g : X → A → ℝ) (S : Finset X) (c : ℝ)
    {B : ℝ} (hg : ∀ x a, 0≤g x a∧g x a≤B) (x : X) (w : List A) :
    0≤pathReward q (fun x a => g x a-c) x w-
      pathReward q (fun x a => deleteCore g S x a-c) x w ∧
    pathReward q (fun x a => g x a-c) x w-
      pathReward q (fun x a => deleteCore g S x a-c) x w≤B*coreVisits q x w S := by
  induction w generalizing x with
  | nil => simp [pathReward,coreVisits,pathDepartures]
  | cons a w ih =>
    have hh := ih (x+q a)
    have he := hg x a
    by_cases h : x∈S
    · simp only [pathReward,deleteCore,h,if_true,coreVisits,pathDepartures,List.filter_cons,
        decide_true,List.length_cons,Nat.cast_succ] at *
      constructor <;> linarith [he.1,he.2,hh.1,hh.2]
    · simp only [pathReward,deleteCore,h,if_false,coreVisits,pathDepartures,List.filter_cons,
        decide_false,Bool.false_eq_true] at *
      constructor <;> linarith [hh.1,hh.2]

/-- Each deletion costs at most the bound times departure count on one
common maximizing simple path. The sum of squared effects is therefore
bounded by B² times the maximal core size times the horizon. -/
theorem simpleValue_weak_self_bounding (q : A → X) (g : X → A → ℝ) (cores : K → Finset X)
    (hd : Pairwise (fun i j => Disjoint (cores i) (cores j))) (x : X) (n s : ℕ) {B : ℝ} (hB : 0≤B)
    (hg : ∀ x a, 0≤g x a∧g x a≤B) (hsize : ∀ i, (cores i).card≤s) (c : ℝ) :
    (∀ i, simpleValue q (fun x a => deleteCore g (cores i) x a-c) x n≤simpleValue q (fun x a => g x a-c) x n) ∧
    ∑ i, (simpleValue q (fun x a => g x a-c) x n-
      simpleValue q (fun x a => deleteCore g (cores i) x a-c) x n)^2≤B^2*s*n := by
  let F := simpleValue q (fun x a => g x a-c) x n
  let G := fun i => simpleValue q (fun x a => deleteCore g (cores i) x a-c) x n
  obtain ⟨w,hlen,hs,he⟩ := simpleValue_attained q (fun x a => g x a-c) x n
  change pathReward q (fun x a => g x a-c) x w=F at he
  have hmono (i : K) : G i≤F := by
    obtain ⟨v,hv,hs',he'⟩ := simpleValue_attained q (fun x a => deleteCore g (cores i) x a-c) x n
    change simpleValue q (fun x a => deleteCore g (cores i) x a-c) x n≤F
    rw [← he']
    exact (sub_nonneg.mp (path_core_deletion q g (cores i) c hg x v).1).trans
      (pathReward_le_simpleValue q (fun x a => g x a-c) x n v hv hs')
  have hcharge (i : K) : F-G i≤B*coreVisits q x w (cores i) := by
    rw [← he]
    have h := path_core_deletion q g (cores i) c hg x w
    have h' := pathReward_le_simpleValue q (fun x a => deleteCore g (cores i) x a-c) x n w hlen hs
    linarith [h.2]
  refine ⟨hmono,?_⟩
  calc
    _ ≤ ∑ i : K, (B*coreVisits q x w (cores i))^2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact pow_le_pow_left₀ (sub_nonneg.mpr (hmono i)) (hcharge i) 2
    _ ≤ ∑ i : K, B^2*s*coreVisits q x w (cores i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hc : (coreVisits q x w (cores i):ℝ)≤s := by
        exact_mod_cast (coreVisits_le_card q x w (cores i) hs).trans (hsize i)
      have hn : 0≤(coreVisits q x w (cores i):ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hn) (sq_nonneg B)]
    _ = B^2*s*(∑ i : K, (coreVisits q x w (cores i):ℝ)) := by rw [Finset.mul_sum]
    _ ≤ B^2*s*n := mul_le_mul_of_nonneg_left (by
      exact_mod_cast (coreVisits_sum_le q x w cores hd).trans hlen) (by positivity)

end
end FiniteRange.Games
