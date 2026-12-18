import FiniteRange.Games.Affine
import FiniteRange.Games.Comparison

/-! L6: horizon-total alternatives to the two-rate proof. The maximum and
minimum of the centered totals over finite ages have one-turn comparison
at every positive peak and negative trough, respectively. -/

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

def peakProfile (rule : Rule) (c : ℝ) (N : ℕ) (x : X) : ℝ :=
  finiteMax (fun n : Fin (N+1) => G.total rule n.val x-c*n.val)

def troughProfile (rule : Rule) (c : ℝ) (N : ℕ) (x : X) : ℝ :=
  finiteMin (fun n : Fin (N+1) => G.total rule n.val x-c*n.val)

theorem peak_evolve (rule : Rule) (c : ℝ) (N : ℕ) (x : X)
    (hx : 0 < G.peakProfile rule c N x) :
    G.peakProfile rule c N x+c ≤ G.T rule (G.peakProfile rule c N) x := by
  let age := argmax (fun n : Fin (N+1) => G.total rule n.val x-c*n.val)
  have ha : G.peakProfile rule c N x = G.total rule age.val x-c*age.val := rfl
  have ha' : 0 < age.val := by
    by_contra! hz
    have hzero : age.val=0 := by omega
    rw [ha,hzero] at hx
    simp [total] at hx
  let m := age.val-1
  have hm : m < N+1 := by dsimp [m]; omega
  have he : age.val=m+1 := by dsimp [m]; omega
  have hcomp (y : X) : G.total rule m y-c*m ≤ G.peakProfile rule c N y :=
    le_finiteMax (fun n : Fin (N+1) => G.total rule n.val y-c*n.val) ⟨m,hm⟩
  have hmono := G.bellman_mono rule 1 1 zero_le_one hcomp x
  change G.T rule (fun y => G.total rule m y-c*m) x ≤ G.T rule (G.peakProfile rule c N) x at hmono
  have hsub : (fun y => G.total rule m y-c*m) = (fun y => G.total rule m y+ -(c*m)) :=
    funext fun y => sub_eq_add_neg _ _
  rw [hsub,Game.T,Game.bellman_add_const] at hmono
  rw [ha,he]
  change G.total rule (m+1) x-c*(↑(m+1):ℝ)+c ≤ _
  change G.total rule (m+1) x+1* -(c*m) ≤ _ at hmono
  push_cast
  unfold Game.T
  linarith

theorem trough_evolve (rule : Rule) (c : ℝ) (N : ℕ) (x : X)
    (hx : G.troughProfile rule c N x < 0) :
    G.T rule (G.troughProfile rule c N) x ≤ G.troughProfile rule c N x+c := by
  let age := argmin (fun n : Fin (N+1) => G.total rule n.val x-c*n.val)
  have ha : G.troughProfile rule c N x = G.total rule age.val x-c*age.val := rfl
  have ha' : 0 < age.val := by
    by_contra! hz
    have hzero : age.val=0 := by omega
    rw [ha,hzero] at hx
    simp [total] at hx
  let m := age.val-1
  have hm : m < N+1 := by dsimp [m]; omega
  have he : age.val=m+1 := by dsimp [m]; omega
  have hcomp (y : X) : G.troughProfile rule c N y ≤ G.total rule m y-c*m :=
    finiteMin_le (fun n : Fin (N+1) => G.total rule n.val y-c*n.val) ⟨m,hm⟩
  have hmono := G.bellman_mono rule 1 1 zero_le_one hcomp x
  change G.T rule (G.troughProfile rule c N) x ≤ G.T rule (fun y => G.total rule m y-c*m) x at hmono
  have hsub : (fun y => G.total rule m y-c*m) = (fun y => G.total rule m y+ -(c*m)) :=
    funext fun y => sub_eq_add_neg _ _
  rw [hsub,Game.T,Game.bellman_add_const] at hmono
  rw [ha,he]
  change _ ≤ G.total rule (m+1) x-c*(↑(m+1):ℝ)+c
  change _ ≤ G.total rule (m+1) x+1* -(c*m) at hmono
  push_cast
  unfold Game.T
  linarith

/-- One-sided cost comparisons of all finite horizon totals pass to both
the maximum and minimum over ages. -/
theorem profile_cost (rule : Rule) (c : ℝ) (N : ℕ) (x y : X) (K : ℝ)
    (hcost : ∀ n ≤ N, G.total rule n x ≤ G.total rule n y+K) :
    G.peakProfile rule c N x ≤ G.peakProfile rule c N y+K ∧
    G.troughProfile rule c N x ≤ G.troughProfile rule c N y+K := by
  let f := fun n : Fin (N+1) => G.total rule n.val x-c*n.val
  let g := fun n : Fin (N+1) => G.total rule n.val y-c*n.val
  have hfg (n : Fin (N+1)) : f n ≤ g n+K := by
    dsimp [f,g]
    have hh := hcost n.val (by omega)
    linarith
  constructor
  · change finiteMax f ≤ finiteMax g+K
    have he := finiteMax_affine 1 K zero_le_one g
    simp only [one_mul] at he
    rw [← he]
    exact finiteMax_mono hfg
  · change finiteMin f ≤ finiteMin g+K
    have he := finiteMin_affine 1 K zero_le_one g
    simp only [one_mul] at he
    rw [← he]
    exact finiteMin_mono hfg

/-- The maximum difference between two terminal profiles at actual
one-turn successors bounds the difference of their Bellman evolutions. -/
theorem T_difference_successor (rule : Rule) (f g : X → ℝ) (x : X) :
    ∃ i j, G.T rule f x-G.T rule g x ≤ f (G.next x i j)-g (G.next x i j) := by
  let pay := fun a : I×J => f (G.next x a.1 a.2)-g (G.next x a.1 a.2)
  let a := argmax pay
  have hmax : ∀ i j, f (G.next x i j)-g (G.next x i j) ≤ pay a :=
    fun i j => le_argmax pay (i,j)
  refine ⟨a.1,a.2,?_⟩
  change G.T rule f x-G.T rule g x ≤ pay a
  have hle : G.T rule f x ≤ G.T rule g x+pay a := by
    unfold T bellman
    rw [← matrixValue_add_const]
    apply matrixValue_mono
    intro i j
    simp only [one_mul]
    linarith [hmax i j]
  linarith

theorem profile_difference_gain (rule : Rule) (c d : ℝ) (N M : ℕ) (x : X)
    (hp : 0 < G.peakProfile rule c N x) (hq : G.troughProfile rule d M x < 0) :
    ∃ i j, (G.peakProfile rule c N x-G.troughProfile rule d M x)+(c-d) ≤
      G.peakProfile rule c N (G.next x i j)-G.troughProfile rule d M (G.next x i j) := by
  have hP := G.peak_evolve rule c N x hp
  have hQ := G.trough_evolve rule d M x hq
  obtain ⟨i,j,h⟩ := G.T_difference_successor rule
    (G.peakProfile rule c N) (G.troughProfile rule d M) x
  exact ⟨i,j,by linarith⟩

end Game
end
end FiniteRange.Games
