import FiniteRangeAudit.Vocabulary.Games.Strategy

/- Copied verbatim from `FiniteRange/Games/RealizedPayoff.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! Realized finite weighted payoff with a specified sequence of
public announcement orders. -/

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

/-- Actual weighted payoff for a specified public order sequence, with
both players' plans allowed to observe the preceding choices. -/
def realizedPayoff (a b : ℝ) :
    (n : ℕ) → MaxPlan I J n → MinPlan I J n → (Fin n → Bool) → X → ℝ
  | 0,.nil,.nil,_,_ => 0
  | n+1,.turn i im inext,.turn j jm jnext,orders,x =>
    if orders 0 then
      let j' := jm i
      a*G.reward x i j'+b*realizedPayoff a b n
        (inext true i j') (jnext true i j') (fun k => orders k.succ) (G.next x i j')
    else
      let i' := im j
      a*G.reward x i' j+b*realizedPayoff a b n
        (inext false i' j) (jnext false i' j) (fun k => orders k.succ) (G.next x i' j)

end Game
end
end FiniteRange.Games
