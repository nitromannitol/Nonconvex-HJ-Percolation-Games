import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! A shortest directed path through a finite set has at most as many
steps as that set has vertices. The endpoint is allowed to leave the set.
This is the loop-erasure count needed in the line excursion argument. -/
namespace FiniteRange.Games

variable {X : Type*}

def BoundedPath (R : X → X → Prop) (S : Finset X) (x y : X) (n : ℕ) : Prop :=
  ∃ v : ℕ → X, v 0=x ∧ v n=y ∧ ∀ i<n, v i ∈ S ∧ R (v i) (v (i+1))

theorem boundedPath_shortest (R : X → X → Prop) (S : Finset X) (x y : X)
    (h : ∃ n, BoundedPath R S x y n) :
    ∃ n ≤ S.card, BoundedPath R S x y n := by
  classical
  let n := Nat.find h
  have hn : BoundedPath R S x y n := Nat.find_spec h
  obtain ⟨v,hv0,hvn,hv⟩ := hn
  have hinj (i j : ℕ) (hi : i<n) (hj : j<n) (hij : i<j) : v i ≠ v j := by
    intro he
    let d := j-i
    let n' := n-d
    let u := fun k : ℕ => if k≤i then v k else v (k+d)
    have hd : 0 < d := by dsimp [d]; omega
    have hn' : n'<n := by dsimp [n',d]; omega
    have hin : i<n' := by dsimp [n',d]; omega
    have hu : BoundedPath R S x y n' := by
      refine ⟨u,by simp [u,hv0],?_,?_⟩
      · have hsum : n'+d=n := by dsimp [n',d]; omega
        simp [u,not_le_of_gt hin,hsum,hvn]
      intro k hk
      by_cases hki : k≤i
      · have hk0 : k<n := hk.trans hn'
        by_cases hki' : k<i
        · have hu₁ : k+1≤i := by omega
          simpa [u,hki,hu₁] using hv k hk0
        · have hk_eq : k=i := by omega
          subst k
          have hnext : ¬ i+1≤i := by omega
          have hsum : i+1+d=j+1 := by dsimp [d]; omega
          simp only [u,le_rfl,if_true,hnext,if_false,hsum]
          exact ⟨(hv i hi).1,by simpa only [he] using (hv j hj).2⟩
      · have hk1 : ¬ k+1≤i := by omega
        have hk' : k+d<n := by dsimp [n',d] at *; omega
        simp only [u,hki,hk1,if_false]
        simpa only [Nat.add_assoc,Nat.add_comm 1 d] using hv (k+d) hk'
    exact (Nat.find_min h hn' hu)
  let f : Fin n → ↥S := fun i => ⟨v i, (hv i i.isLt).1⟩
  have hf : Function.Injective f := by
    intro i j hEq
    have he : v (i:ℕ)=v (j:ℕ) := congrArg Subtype.val hEq
    apply Fin.ext
    rcases lt_trichotomy (i:ℕ) (j:ℕ) with hlt | h | hgt
    · exact (hinj i j i.isLt j.isLt hlt he).elim
    · exact h
    · exact (hinj j i j.isLt i.isLt hgt he.symm).elim
  have hc := Fintype.card_le_of_injective f hf
  exact ⟨n,by simpa using hc,⟨v,hv0,hvn,hv⟩⟩

/-- Edge increments give the height bound on a finite reachable region. -/
theorem boundedPath_height (R : X → X → Prop) (S : Finset X)
    (W : X → ℝ) {B : ℝ} (hB : 0 ≤ B) (hstep : ∀ x y, R x y → W y ≤ W x+B)
    {x y : X} (h : ∃ n, BoundedPath R S x y n) : W y ≤ W x+B*S.card := by
  obtain ⟨n,hn,⟨v,hv0,hvn,hv⟩⟩ := boundedPath_shortest R S x y h
  have hbound : ∀ k≤n, W (v k) ≤ W x+B*k := by
    intro k
    induction k with
    | zero => simp [hv0]
    | succ k ih =>
      intro hk
      have hk' : k<n := by omega
      have hh := hstep _ _ (hv k hk').2
      push_cast
      linarith [ih hk'.le]
  rw [← hvn]
  refine (hbound n le_rfl).trans ?_
  gcongr

end FiniteRange.Games
