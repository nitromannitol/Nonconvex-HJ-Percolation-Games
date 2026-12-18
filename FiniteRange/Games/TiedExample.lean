import FiniteRange.Games.EscapingTiedTrees
import FiniteRange.Games.TreeVisitSpatial
import FiniteRange.Games.DirectionChain

/-! O4 example. Max-first: each ordinary row forces one positive
basis jump; the additional row allows Min to choose either sign
of their sum. The retained tree at each unit symbol zero contains
only zero-tilt positive basis steps. -/

open scoped Classical RealInnerProductSpace
namespace FiniteRange.Games
noncomputable section

variable {d : ℕ}

def tiedExampleTree (d : ℕ) : TurnTree (Fin (d+1)×Fin 2) :=
  .maxChoice d (fun i => .minChoice 1 (fun j => .leaf (i,j)))

def tiedExampleMoves (d : ℕ) (a : Fin (d+1)×Fin 2) : Site d :=
  Fin.lastCases (if a.2=0 then (fun _=>1) else (fun _=> -1))
    (fun i => fun k => if k=i then 1 else 0) a.1

def tiedExampleOnes (d : ℕ) : Site d := fun _ => 1

def tiedExampleBasis (i : Fin d) : Site d := fun k => if k=i then 1 else 0

theorem tiedExampleMoves_basis (i : Fin d) (j : Fin 2) :
    tiedExampleMoves d (i.castSucc,j)=tiedExampleBasis i := by
  simp [tiedExampleMoves]
  rfl

theorem tiedExampleMoves_special (j : Fin 2) :
    tiedExampleMoves d (Fin.last d,j)=if j=0 then tiedExampleOnes d else -tiedExampleOnes d := by
  simp [tiedExampleMoves,tiedExampleOnes]
  rfl

theorem linearPotential_basis (p : Space d) (i : Fin d) :
    linearPotential p (tiedExampleBasis i)=p i := by
  change ⟪p,embed (tiedExampleBasis i)⟫=p i
  rw [PiLp.inner_apply]
  simp [embed,tiedExampleBasis,Real.inner_apply,Int.cast_ite,Finset.sum_ite_eq']

theorem linearPotential_ones (p : Space d) :
    linearPotential p (tiedExampleOnes d)=∑ i : Fin d,p i := by
  change ⟪p,embed (tiedExampleOnes d)⟫=_
  rw [PiLp.inner_apply]
  simp [embed,tiedExampleOnes,Real.inner_apply]

theorem tiedExample_row_basis (p : Space d) (i : Fin d) :
    (TurnTree.minChoice 1 (fun j => TurnTree.leaf (i.castSucc,j))).value
      (fun a=> -linearPotential p (tiedExampleMoves d a))= -p i := by
  change finiteMin (fun j : Fin 2=> -linearPotential p (tiedExampleMoves d (i.castSucc,j)))= -p i
  simp_rw [tiedExampleMoves_basis,linearPotential_basis,finiteMin_const]

theorem tiedExample_row_special (p : Space d) :
    (TurnTree.minChoice 1 (fun j => TurnTree.leaf (Fin.last d,j))).value
      (fun a=> -linearPotential p (tiedExampleMoves d a))= -|∑ i : Fin d,p i| := by
  let S := ∑ i : Fin d,p i
  have hf (j : Fin 2) : -linearPotential p (tiedExampleMoves d (Fin.last d,j))=
      if j=0 then -S else S := by
    rw [tiedExampleMoves_special]
    split <;> simp [S,linearPotential_ones]
  simp only [TurnTree.value,hf]
  change finiteMin (fun j : Fin 2=>if j=0 then -S else S)= -|S|
  apply le_antisymm
  · rcases le_total 0 S with h|h
    · simpa [abs_of_nonneg h] using finiteMin_le (fun j : Fin 2 => if j=0 then -S else S) 0
    · simpa [abs_of_nonpos h] using finiteMin_le (fun j : Fin 2 => if j=0 then -S else S) 1
  · apply le_finiteMin
    intro j
    split
    · linarith only [le_abs_self S]
    · linarith only [neg_le_abs S]

theorem tiedExample_coordinates (p : Space d) (hp : ‖p‖=1)
    (hσ : (tiedExampleTree d).value (fun a=> -linearPotential p (tiedExampleMoves d a))=0) :
    (∀ i, 0≤p i) ∧ 0<∑ i : Fin d,p i ∧ ∃ i,p i=0 := by
  let g := fun a=> -linearPotential p (tiedExampleMoves d a)
  let child := fun i : Fin (d+1) => TurnTree.minChoice 1 (fun j => TurnTree.leaf (i,j))
  have hle (i : Fin (d+1)) : (child i).value g≤0 := (le_finiteMax (fun i => (child i).value g) i).trans_eq hσ
  have hnon (i : Fin d) : 0≤p i := by
    have hh := hle i.castSucc
    change (TurnTree.minChoice 1 (fun j => TurnTree.leaf (i.castSucc,j))).value g≤0 at hh
    rw [tiedExample_row_basis] at hh
    linarith
  have hpos : 0<∑ i : Fin d,p i := by
    by_contra! hn
    have hzero (i : Fin d) : p i=0 := le_antisymm
      ((Finset.single_le_sum (fun i _ => hnon i) (Finset.mem_univ i)).trans hn) (hnon i)
    have h : p=0 := by ext i; exact hzero i
    rw [h,norm_zero] at hp
    norm_num at hp
  have he : (child (argmax (fun i => (child i).value g))).value g=0 := hσ
  let i := argmax (fun i => (child i).value g)
  change (child i).value g=0 at he
  have hlast : i≠Fin.last d := by
    intro hh
    rw [hh] at he
    change (TurnTree.minChoice 1 (fun j => TurnTree.leaf (Fin.last d,j))).value g=0 at he
    rw [tiedExample_row_special,abs_of_pos hpos] at he
    linarith
  obtain ⟨k,hk⟩ := Fin.exists_castSucc_eq.mpr hlast
  rw [← hk] at he
  refine ⟨hnon,hpos,k,?_⟩
  change (TurnTree.minChoice 1 (fun j => TurnTree.leaf (k.castSucc,j))).value g=0 at he
  rw [tiedExample_row_basis] at he
  linarith


theorem TurnTree.planValue_ge_allLeaves {A : Type*} (tree : TurnTree A) (f : A→ℝ) (c : ℝ)
    (h : tree.AllLeaves (fun a=>c≤f a)) (p : TurnTree.MaxTurnPlan tree) (q : TurnTree.MinTurnPlan tree) :
    c≤tree.planValue f p q := by
  induction tree with
  | leaf a => cases p; cases q; exact h
  | maxChoice n child ih =>
    cases p with | maxChoice i p =>
    cases q with | maxChoice q =>
    exact ih i (h i) p (q i)
  | minChoice n child ih =>
    cases p with | minChoice p =>
    cases q with | minChoice i q =>
    exact ih i (h i) (p i) q
  | chance n w hp mass child ih =>
    cases p with | chance p =>
    cases q with | chance q =>
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (ih i (h i) (p i) (q i)) (hp i))
    rw [← Finset.sum_mul,mass,one_mul] at hh
    exact hh

theorem tiedExample_zero_symbol (p : Space d) (hnon : ∀ i, 0≤p i) (hz : ∃ i,p i=0) :
    (tiedExampleTree d).value (fun a=> -linearPotential p (tiedExampleMoves d a))=0 := by
  let f := fun a=> -linearPotential p (tiedExampleMoves d a)
  let child := fun i : Fin (d+1) => TurnTree.minChoice 1 (fun j => TurnTree.leaf (i,j))
  change finiteMax (fun i => (child i).value f)=0
  apply le_antisymm
  · apply finiteMax_le
    intro i
    induction i using Fin.lastCases with
    | last =>
      change (TurnTree.minChoice 1 (fun j=>TurnTree.leaf (Fin.last d,j))).value f≤0
      rw [tiedExample_row_special]
      exact neg_nonpos.mpr (abs_nonneg _)
    | cast i =>
      change (TurnTree.minChoice 1 (fun j=>TurnTree.leaf (i.castSucc,j))).value f≤0
      rw [tiedExample_row_basis]
      exact neg_nonpos.mpr (hnon i)
  · obtain ⟨i,hi⟩ := hz
    have hh := le_finiteMax (fun i => (child i).value f) i.castSucc
    change (TurnTree.minChoice 1 (fun j=>TurnTree.leaf (i.castSucc,j))).value f≤_ at hh
    rw [tiedExample_row_basis,hi,neg_zero] at hh
    exact hh

theorem tiedExample_retained_leaves (p : Space d) (hp : ‖p‖=1)
    (hσ : (tiedExampleTree d).value (fun a=> -linearPotential p (tiedExampleMoves d a))=0) :
    ((tiedExampleTree d).orderedRetained (fun a=> -linearPotential p (tiedExampleMoves d a))).AllLeaves
      (fun a=>∃ i, p i=0 ∧ tiedExampleMoves d a=tiedExampleBasis i) := by
  let f := fun a=> -linearPotential p (tiedExampleMoves d a)
  let child := fun i : Fin (d+1) => TurnTree.minChoice 1 (fun j => TurnTree.leaf (i,j))
  obtain ⟨_,hpos,_⟩ := tiedExample_coordinates p hp hσ
  change ∀ i : Fin ((TurnTree.maxOptimalSet f child).card-1+1),
    ((child (TurnTree.retainedIndex (TurnTree.maxOptimalSet f child) (TurnTree.maxOptimalSet_nonempty f child) i)).orderedRetained f).AllLeaves _
  intro i
  let k := TurnTree.retainedIndex (TurnTree.maxOptimalSet f child) (TurnTree.maxOptimalSet_nonempty f child) i
  have hk : (child k).value f=0 := (Finset.mem_filter.mp (TurnTree.retainedIndex_mem _ _ i)).2.trans hσ
  have hne : k≠Fin.last d := by
    intro he
    rw [he] at hk
    change (TurnTree.minChoice 1 (fun j=>TurnTree.leaf (Fin.last d,j))).value f=0 at hk
    rw [tiedExample_row_special,abs_of_pos hpos] at hk
    linarith
  obtain ⟨l,hl⟩ := Fin.exists_castSucc_eq.mpr hne
  change ((child k).orderedRetained f).AllLeaves _
  rw [← hl] at hk ⊢
  change (TurnTree.minChoice 1 (fun j=>TurnTree.leaf (l.castSucc,j))).value f=0 at hk
  rw [tiedExample_row_basis,neg_eq_zero] at hk
  intro j
  change ∃ i, p i=0 ∧ tiedExampleMoves d (l.castSucc,_)=tiedExampleBasis i
  exact ⟨l,hk,tiedExampleMoves_basis _ _⟩

theorem tiedExample_retained_gain (p : Space d) (hp : ‖p‖=1)
    (hσ : (tiedExampleTree d).value (fun a=> -linearPotential p (tiedExampleMoves d a))=0) :
    ∀ P : TurnTree.MaxTurnPlan ((tiedExampleTree d).orderedRetained (fun a=> -linearPotential p (tiedExampleMoves d a))),
      ∀ Q : TurnTree.MinTurnPlan ((tiedExampleTree d).orderedRetained (fun a=> -linearPotential p (tiedExampleMoves d a))),
      1≤((tiedExampleTree d).orderedRetained (fun a=> -linearPotential p (tiedExampleMoves d a))).planValue
        (fun a=>linearPotential (embed (tiedExampleOnes d)) (tiedExampleMoves d a)) P Q := by
  let T := (tiedExampleTree d).orderedRetained (fun a=> -linearPotential p (tiedExampleMoves d a))
  have hleaf : T.AllLeaves (fun a=>1≤linearPotential (embed (tiedExampleOnes d)) (tiedExampleMoves d a)) :=
    T.allLeaves_imp (tiedExample_retained_leaves p hp hσ) (by
      rintro a ⟨i,_,hi⟩
      rw [hi,linearPotential_basis]
      norm_num [embed,tiedExampleOnes])
  exact fun P Q => T.planValue_ge_allLeaves _ 1 hleaf P Q

theorem tiedExample_max_visit (i : Fin d) (x : Site d) :
    (tiedExampleTree d).MaxTreeVisit (tiedExampleMoves d) x (x+tiedExampleBasis i) 1 := by
  intro n
  let tree := tiedExampleTree d
  let q := tiedExampleMoves d
  let y := x+tiedExampleBasis i
  let f := fun w : List (Fin (d+1)×Fin 2) => -(TurnTree.hittingTurns q y x w:ℝ)
  let T := tree.pathTree n
  have hh : tree.dual.hittingValue q y n x≤1 := by
    cases n with
    | zero => simp [TurnTree.hittingValue]
    | succ n =>
      rw [TurnTree.hittingValue]
      split
      · norm_num
      · change 1+finiteMin (fun k : Fin (d+1) => finiteMax (fun j : Fin 2 =>
          tree.dual.hittingValue q y n (x+q (k,j))))≤1
        have hle := finiteMin_le (fun k : Fin (d+1) => finiteMax (fun j : Fin 2 =>
          tree.dual.hittingValue q y n (x+q (k,j)))) i.castSucc
        have hz (j : Fin 2) : tree.dual.hittingValue q y n (x+q (i.castSucc,j))=0 := by
          rw [show q (i.castSucc,j)=tiedExampleBasis i from tiedExampleMoves_basis i j]
          cases n <;> simp [y,TurnTree.hittingValue]
        simp_rw [hz,finiteMax_const] at hle
        linarith
  rw [TurnTree.hittingValue_pathTree,← tree.dual_pathTree] at hh
  have he : T.dual.value (fun w=>(TurnTree.hittingTurns q y x w:ℝ))= -T.value f := by
    simpa [f] using T.dual_value_neg f
  change T.dual.value (fun w=>(TurnTree.hittingTurns q y x w:ℝ))≤1 at hh
  rw [he] at hh
  refine ⟨T.maxPlan f,fun Q=>?_⟩
  have h := T.maxPlan_guarantee f Q
  have hn := T.planValue_affine (T.maxPlan f) Q (fun w=>(TurnTree.hittingTurns q y x w:ℝ)) (-1) 0
  have hh' : T.planValue f (T.maxPlan f) Q= -(T.planValue (fun w=>(TurnTree.hittingTurns q y x w:ℝ)) (T.maxPlan f) Q) := by
    simpa [f] using hn
  rw [hh'] at h
  linarith only [h,hh]

theorem tiedExample_negative_basis_compare (g : Site d→(Fin (d+1)×Fin 2)→ℝ) {M : ℝ} (hM : 0≤M)
    (hpay : ∀ x a, |g x a|≤M) (i : Fin d) (x : Site d) (n : ℕ) :
    (tiedExampleTree d).total (tiedExampleMoves d) g n x-
      (tiedExampleTree d).total (tiedExampleMoves d) g n (x-tiedExampleBasis i)≤2*M := by
  have hh := (tiedExample_max_visit i (x-tiedExampleBasis i)).total_comparison g hM hpay n
  rw [sub_add_cancel,mul_one] at hh
  exact hh

theorem tiedExample_ordered_compare (g : Site d→(Fin (d+1)×Fin 2)→ℝ) {M : ℝ} (hM : 0≤M)
    (hpay : ∀ x a, |g x a|≤M) (m : Fin d→ℕ) (x : Site d) (n : ℕ) :
    let F := (tiedExampleTree d).total (tiedExampleMoves d) g n
    F x-F (x+directionSum (fun i=> -tiedExampleBasis i) m)≤2*M*∑ i, (m i:ℝ) := by
  dsimp only
  let F := (tiedExampleTree d).total (tiedExampleMoves d) g n
  have hh (i : Fin d) (k : ℕ) (y : Site d) :
      F y-F (y+k • (-tiedExampleBasis i))≤2*M*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul,← add_assoc,← sub_eq_add_neg,Nat.cast_succ]
      have h := tiedExample_negative_basis_compare g hM hpay i (y+k • (-tiedExampleBasis i)) n
      change F (y+k • (-tiedExampleBasis i))-F (y+k • (-tiedExampleBasis i)-tiedExampleBasis i)≤2*M at h
      linarith only [ih,h]
  have h := direction_chain (fun i=> -tiedExampleBasis i) m F x 0 (fun _=>2*M)
    (fun s i _ => by simpa using hh i (m i) (directionPath (fun i=> -tiedExampleBasis i) m x s))
  simpa [Finset.mul_sum] using h

end
end FiniteRange.Games
