import FiniteRange.Games.SeparatedRank
import FiniteRange.Games.DensityGames

/-! G3 and G4: the concrete benchmark and diagonal-edge move arrays
have positive rank, no zero jump, and the common jump norm √2. -/

namespace FiniteRange.Games

noncomputable section

theorem benchmarkMoves_length (i j : Bool) : ‖embed (benchmarkMoves i j)‖=Real.sqrt 2 := by
  have he : benchmarkMoves i j=edgeMoves j i := by
    simp only [benchmarkMoves,edgeMoves,separatedMoves]
    abel
  rw [he,edgeMove_length]

theorem benchmarkMoves_ne_zero (i j : Bool) : benchmarkMoves i j≠0 :=
  separated_moves_ne_zero verticalStep horizontalStep benchmark_axes_independent i j

theorem edgeMoves_ne_zero (i j : Bool) : edgeMoves i j≠0 :=
  separated_moves_ne_zero horizontalStep verticalStep edge_axes_independent i j

theorem benchmarkMoves_rank : 1<Module.rank ℝ (moveSpan benchmarkMoves) :=
  separated_move_rank verticalStep horizontalStep benchmark_axes_independent

theorem edgeMoves_rank : 1<Module.rank ℝ (moveSpan edgeMoves) :=
  separated_move_rank horizontalStep verticalStep edge_axes_independent

end
end FiniteRange.Games
