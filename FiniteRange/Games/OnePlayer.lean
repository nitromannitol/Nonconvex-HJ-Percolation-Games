import FiniteRange.Games.Affine
import Mathlib.Data.List.OfFn

/-! O2: with Min's action set a singleton, the Bellman total is the
unrestricted finite path maximum. Fixed-endpoint maxima concatenate under
translation, including repeated actions with equal displacements. -/

namespace FiniteRange.Games

noncomputable section

variable {X A : Type*} [AddCommGroup X] [Fintype A] [Nonempty A]

def actionWords (n : ℕ) : Finset (List A) := by
  classical
  exact Finset.univ.image (fun f : Fin n → A => List.ofFn f)

omit [Nonempty A] in
theorem mem_actionWords {n : ℕ} {w : List A} : w ∈ actionWords n ↔ w.length = n := by
  classical
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h
    simp
  · intro h
    subst n
    apply Finset.mem_image.mpr
    exact ⟨w.get,Finset.mem_univ _,List.ofFn_get _⟩

omit [Fintype A] [Nonempty A] in
def pathDisplacement (q : A → X) (w : List A) : X :=
  (w.map q).sum

omit [Fintype A] [Nonempty A] in
def pathReward (q : A → X) (g : X → A → ℝ) : X → List A → ℝ
  | _, [] => 0
  | x, i::w => g x i+pathReward q g (x+q i) w

omit [Fintype A] [Nonempty A] in
theorem pathDisplacement_append (q : A → X) (w w' : List A) :
    pathDisplacement q (w++w') = pathDisplacement q w+pathDisplacement q w' := by
  simp [pathDisplacement,List.sum_append]

omit [Fintype A] [Nonempty A] in
theorem pathReward_append (q : A → X) (g : X → A → ℝ) (x : X) (w w' : List A) :
    pathReward q g x (w++w') =
      pathReward q g x w+pathReward q g (x+pathDisplacement q w) w' := by
  induction w generalizing x with
  | nil => simp [pathReward,pathDisplacement]
  | cons i w ih =>
    simp only [List.cons_append,pathReward,ih,pathDisplacement,List.map_cons,List.sum_cons]
    rw [show x+q i+(w.map q).sum = x+(q i+(w.map q).sum) by abel]
    ring

omit [Fintype A] [Nonempty A] in
theorem pathReward_bound (q : A → X) (g : X → A → ℝ) {B : ℝ}
    (hg : ∀ x i, 0 ≤ g x i ∧ g x i ≤ B) (x : X) (w : List A) :
    0 ≤ pathReward q g x w ∧ pathReward q g x w ≤ B*w.length := by
  induction w generalizing x with
  | nil => simp [pathReward]
  | cons i w ih =>
    obtain ⟨hl,hu⟩ := ih (x+q i)
    cases hg x i with
    | intro hl' hu' =>
      simp only [pathReward,List.length_cons,Nat.cast_add,Nat.cast_one]
      constructor <;> linarith

omit [Fintype A] [Nonempty A] in
theorem pathReward_nonneg (q : A → X) (g : X → A → ℝ)
    (hg : ∀ x i, 0 ≤ g x i) (x : X) (w : List A) :
    0 ≤ pathReward q g x w := by
  induction w generalizing x with
  | nil => simp [pathReward]
  | cons i w ih => exact add_nonneg (hg x i) (ih (x+q i))

/-- An endpoint value with a zero fallback that is redundant whenever the
endpoint is feasible and the payments are nonnegative. -/
def endpointValues [DecidableEq X] (q : A → X) (g : X → A → ℝ)
    (n : ℕ) (x z : X) : Finset ℝ := by
  classical
  exact insert 0 (((actionWords n).filter (fun w => x+pathDisplacement q w = z)).image (pathReward q g x))

def endpointTotal [DecidableEq X] (q : A → X) (g : X → A → ℝ) (n : ℕ) (x z : X) : ℝ := by
  classical
  exact (endpointValues q g n x z).max' (by simp [endpointValues])

omit [Nonempty A] in
theorem endpointTotal_nonneg [DecidableEq X] (q : A → X) (g : X → A → ℝ)
    (n : ℕ) (x z : X) : 0 ≤ endpointTotal q g n x z := by
  classical
  exact Finset.le_max' _ _ (by simp [endpointValues])

omit [Nonempty A] in
theorem pathReward_le_endpointTotal [DecidableEq X] (q : A → X) (g : X → A → ℝ)
    (n : ℕ) (x z : X) (w : List A) (hn : w.length=n) (hz : x+pathDisplacement q w=z) :
    pathReward q g x w ≤ endpointTotal q g n x z := by
  classical
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨w,Finset.mem_filter.mpr ⟨mem_actionWords.mpr hn,hz⟩,rfl⟩)

omit [Nonempty A] in
theorem endpointTotal_attained [DecidableEq X] (q : A → X) (g : X → A → ℝ)
    (hg : ∀ x i, 0 ≤ g x i) (n : ℕ) (x z : X)
    (hreach : ∃ w : List A, w.length=n ∧ x+pathDisplacement q w=z) :
    ∃ w : List A, w.length=n ∧ x+pathDisplacement q w=z ∧
      pathReward q g x w = endpointTotal q g n x z := by
  classical
  have hmem := Finset.max'_mem (endpointValues q g n x z) (by simp [endpointValues])
  change endpointTotal q g n x z ∈ endpointValues q g n x z at hmem
  simp only [endpointValues,Finset.mem_insert,Finset.mem_image,Finset.mem_filter] at hmem
  rcases hmem with hzero|⟨w,⟨hw,hz⟩,he⟩
  · obtain ⟨w,hw,hz⟩ := hreach
    refine ⟨w,hw,hz,le_antisymm (pathReward_le_endpointTotal q g n x z w hw hz) ?_⟩
    rw [hzero]
    exact pathReward_nonneg q g hg x w
  · exact ⟨w,mem_actionWords.mp hw,hz,he⟩

omit [Nonempty A] in
/-- Fixed feasible endpoints superadd under concatenation. -/
theorem endpointTotal_superadd [DecidableEq X] (q : A → X) (g : X → A → ℝ)
    (hg : ∀ x i, 0 ≤ g x i) (n m : ℕ) (x y z : X)
    (hxy : ∃ w : List A, w.length=n ∧ x+pathDisplacement q w=y)
    (hyz : ∃ w : List A, w.length=m ∧ y+pathDisplacement q w=z) :
    endpointTotal q g n x y+endpointTotal q g m y z ≤ endpointTotal q g (n+m) x z := by
  obtain ⟨w,hn,hy,hw⟩ := endpointTotal_attained q g hg n x y hxy
  obtain ⟨v,hm,hz,hv⟩ := endpointTotal_attained q g hg m y z hyz
  have h := pathReward_le_endpointTotal q g (n+m) x z (w++v) (by simp [hn,hm])
    (by rw [pathDisplacement_append,← add_assoc,hy,hz])
  rw [pathReward_append,hy,hw,hv] at h
  exact h

/-- Max is the only active player, so all observed orders give the same
unrestricted path maximum. -/
def singlePlayerGame (q : A → X) (g : X → A → ℝ) : Game X A Unit :=
  latticeGame (fun i _ => q i) (fun x i _ => g x i)

theorem singlePlayer_T (q : A → X) (g : X → A → ℝ) (rule : Rule) (f : X → ℝ) (x : X) :
    (singlePlayerGame q g).T rule f x = finiteMax (fun i => g x i+f (x+q i)) := by
  have hmin (h : Unit → ℝ) : finiteMin h = h () := by
    exact le_antisymm (finiteMin_le _ _) (le_finiteMin _ _ (fun ⟨⟩ => le_rfl))
  have hmin' (r : ℝ) : finiteMin (fun _ : Unit => r) = r := hmin _
  have hmax : maxFirstValue (fun i (_:Unit) => g x i+f (x+q i)) =
      finiteMax (fun i => g x i+f (x+q i)) := by simp [maxFirstValue,hmin']
  have hminFirst : minFirstValue (fun i (_:Unit) => g x i+f (x+q i)) =
      finiteMax (fun i => g x i+f (x+q i)) := by simp [minFirstValue,hmin']
  simp only [Game.T,Game.bellman,singlePlayerGame,latticeGame,one_mul]
  cases rule <;> simp only [matrixValue,hmax,hminFirst]
  ring

theorem singlePlayer_total_attained (q : A → X) (g : X → A → ℝ) (rule : Rule)
    (n : ℕ) (x : X) :
    ∃ w : List A, w.length=n ∧ pathReward q g x w = (singlePlayerGame q g).total rule n x := by
  induction n generalizing x with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    let f := (singlePlayerGame q g).total rule n
    let i := argmax (fun i => g x i+f (x+q i))
    obtain ⟨w,hw,hpay⟩ := ih (x+q i)
    refine ⟨i::w,by simp [hw],?_⟩
    change g x i+pathReward q g (x+q i) w = (singlePlayerGame q g).T rule f x
    rw [hpay,singlePlayer_T]
    exact rfl

theorem singlePlayer_total_ge_path (q : A → X) (g : X → A → ℝ) (rule : Rule)
    (x : X) (w : List A) :
    pathReward q g x w ≤ (singlePlayerGame q g).total rule w.length x := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons i w ih =>
    change g x i+pathReward q g (x+q i) w ≤
      (singlePlayerGame q g).T rule ((singlePlayerGame q g).total rule w.length) x
    rw [singlePlayer_T]
    exact (add_le_add_right (ih (x+q i)) _).trans (le_finiteMax (fun i => g x i+(singlePlayerGame q g).total rule w.length (x+q i)) i)

end
end FiniteRange.Games
