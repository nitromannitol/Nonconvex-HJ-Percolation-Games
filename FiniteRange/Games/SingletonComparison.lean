import FiniteRange.Games.OnePlayer
import FiniteRange.Games.Blocks

/-! S1/O2: an arbitrary singleton action type is equivalent to the
singleton active-player path game. Adding a deterministic constant to
every payment adds the corresponding total geometric mass. -/

namespace FiniteRange.Games

noncomputable section

variable {X I J : Type*} [AddCommGroup X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

namespace Game

theorem evaluation_add_payment (G H : Game X I J) (c : ℝ)
    (hnext : ∀ x i j, H.next x i j=G.next x i j)
    (hpay : ∀ x i j, H.reward x i j=G.reward x i j+c)
    (rule : Rule) (a b : ℝ) (n : ℕ) (x : X) :
    H.evaluation rule a b n x=G.evaluation rule a b n x+a*weightMass b n*c := by
  induction n generalizing x with
  | zero => simp [weightMass]
  | succ n ih =>
    simp only [evaluation_succ,bellman,hpay,hnext,ih]
    have he : (fun i j => a*(G.reward x i j+c)+b*(G.evaluation rule a b n (G.next x i j)+a*weightMass b n*c))=
      fun i j => (a*G.reward x i j+b*G.evaluation rule a b n (G.next x i j))+
        (a*c+b*(a*weightMass b n*c)) := by funext i j; ring
    rw [he,matrixValue_add_const,weightMass]
    ring

theorem average_add_payment (G H : Game X I J) (c : ℝ)
    (hnext : ∀ x i j, H.next x i j=G.next x i j)
    (hpay : ∀ x i j, H.reward x i j=G.reward x i j+c)
    (rule : Rule) {n : ℕ} (hn : 0<n) (x : X) :
    H.average rule n x=G.average rule n x+c := by
  unfold Game.average Game.total
  rw [evaluation_add_payment G H c hnext hpay,weightMass_one,one_mul]
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp

end Game

variable [Subsingleton J]

theorem singleton_evaluation (q : I → J → X) (g : X → I → J → ℝ) (j₀ : J)
    (rule : Rule) (a b : ℝ) (n : ℕ) (x : X) :
    (latticeGame q g).evaluation rule a b n x=
      (singlePlayerGame (fun i => q i j₀) (fun x i => g x i j₀)).evaluation rule a b n x := by
  have hmatrix (f : I → J → ℝ) : matrixValue rule f=finiteMax (fun i => f i j₀) := by
    have hmin (h : J → ℝ) : finiteMin h=h j₀ :=
      le_antisymm (finiteMin_le _ _) (le_finiteMin _ _ (fun j => by rw [Subsingleton.elim j j₀]))
    have h₁ : maxFirstValue f=finiteMax (fun i => f i j₀) := by simp [maxFirstValue,hmin]
    have h₂ : minFirstValue f=finiteMax (fun i => f i j₀) := by simp [minFirstValue,hmin]
    cases rule <;> simp only [matrixValue,h₁,h₂]
    ring
  have hunit (f : I → Unit → ℝ) : matrixValue rule f=finiteMax (fun i => f i ()) := by
    have hmin (h : Unit → ℝ) : finiteMin h=h () :=
      le_antisymm (finiteMin_le _ _) (le_finiteMin _ _ (fun ⟨⟩ => le_rfl))
    have h₁ : maxFirstValue f=finiteMax (fun i => f i ()) := by simp [maxFirstValue,hmin]
    have h₂ : minFirstValue f=finiteMax (fun i => f i ()) := by simp [minFirstValue,hmin]
    cases rule <;> simp only [matrixValue,h₁,h₂]
    ring
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [Game.evaluation_succ,Game.bellman,hmatrix,hunit,latticeGame,singlePlayerGame]
    congr 1
    funext i
    exact congrArg (fun t : ℝ => a*g x i j₀+b*t) (ih (x+q i j₀))

theorem singleton_average (q : I → J → X) (g : X → I → J → ℝ) (j₀ : J)
    (rule : Rule) (n : ℕ) (x : X) :
    (latticeGame q g).average rule n x=
      (singlePlayerGame (fun i => q i j₀) (fun x i => g x i j₀)).average rule n x := by
  unfold Game.average Game.total
  rw [singleton_evaluation q g j₀]

end
end FiniteRange.Games
