import FiniteRange.Games.TreeTotal

/-! Observed turn trees compose by replacing every leaf with the next
observed tree. The actual Bellman value is backward induction through
the resulting full finite tree. -/

namespace FiniteRange.Games

noncomputable section

namespace TurnTree

variable {A B C : Type*}

def bind (next : A→TurnTree B) : TurnTree A→TurnTree B
  | .leaf a => next a
  | .maxChoice n child => .maxChoice n (fun i => bind next (child i))
  | .minChoice n child => .minChoice n (fun i => bind next (child i))
  | .chance n w hw mass child => .chance n w hw mass (fun i => bind next (child i))

def map (f : A→B) (tree : TurnTree A) : TurnTree B := tree.bind (fun a => .leaf (f a))

theorem value_bind (tree : TurnTree A) (next : A→TurnTree B) (f : B→ℝ) :
    (tree.bind next).value f=tree.value (fun a => (next a).value f) := by
  induction tree with
  | leaf a => rfl
  | maxChoice n child ih => simp only [bind,value,ih]
  | minChoice n child ih => simp only [bind,value,ih]
  | chance n w hw mass child ih => simp only [bind,value,ih]

theorem value_map (tree : TurnTree A) (g : A→B) (f : B→ℝ) : (tree.map g).value f=tree.value (f ∘ g) :=
  tree.value_bind (fun a => .leaf (g a)) f

def pathTree (tree : TurnTree A) : ℕ→TurnTree (List A)
  | 0 => .leaf []
  | n+1 => tree.bind (fun a => (pathTree tree n).map (List.cons a))

theorem pathTree_value (tree : TurnTree A) (f : List A→ℝ) (n : ℕ) :
    (tree.pathTree (n+1)).value f=tree.value (fun a => (tree.pathTree n).value (fun w => f (a::w))) := by
  rw [pathTree,value_bind]
  congr 1
  funext a
  exact value_map _ _ _

theorem pathTree_additive (tree : TurnTree A) (f : A→ℝ) (n : ℕ) :
    (tree.pathTree n).value (fun path => (path.map f).sum)=tree.value f*n := by
  induction n with
  | zero => simp [pathTree,value]
  | succ n ih =>
    rw [pathTree_value]
    have h (a : A) : (tree.pathTree n).value (fun w => ((a::w).map f).sum)=f a+tree.value f*n := by
      simp only [List.map_cons,List.sum_cons]
      have hh := (tree.pathTree n).value_add_const (fun path => (path.map f).sum) (f a)
      simp_rw [add_comm (f a)]
      rw [hh,ih]
    simp_rw [h]
    rw [tree.value_add_const]
    push_cast
    ring

variable {X : Type*} [AddCommGroup X]

def pathEnd (q : A→X) (x : X) : List A→X
  | []=>x
  | a::w => pathEnd q (x+q a) w

def pathPay (q : A→X) (g : X→A→ℝ) (x : X) : List A→ℝ
  | []=>0
  | a::w => g x a+pathPay q g (x+q a) w

theorem pathTree_total (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) (n : ℕ) (x : X) :
    (tree.pathTree n).value (pathPay q g x)=tree.total q g n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pathTree_value]
    change tree.value (fun a => (tree.pathTree n).value (fun w => g x a+pathPay q g (x+q a) w))=
      tree.value (fun a => g x a+tree.total q g n (x+q a))
    congr 1
    funext a
    have h := (tree.pathTree n).value_add_const (pathPay q g (x+q a)) (g x a)
    simp_rw [add_comm (g x a)]
    rw [h,ih]

theorem pathTree_total_terminal (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) (f : X→ℝ) (n : ℕ) (x : X) :
    (tree.pathTree (n+1)).value (fun w => pathPay q g x w+f (pathEnd q x w))=
      tree.value (fun a => g x a+(tree.pathTree n).value (fun w => pathPay q g (x+q a) w+f (pathEnd q (x+q a) w))) := by
  rw [pathTree_value]
  congr 1
  funext a
  have hh := (tree.pathTree n).value_add_const (fun w => pathPay q g (x+q a) w+f (pathEnd q (x+q a) w)) (g x a)
  simpa only [pathPay,pathEnd,add_assoc,add_left_comm,add_comm] using hh

end TurnTree
end
end FiniteRange.Games
