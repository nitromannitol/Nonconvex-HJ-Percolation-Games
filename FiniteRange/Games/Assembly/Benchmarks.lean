import FiniteRange.Games.Assembly.DensityLimit
import FiniteRange.Games.BenchmarkCosets

/-! Simultaneous density limits for the scalar departure reward
and the costs of undirected diagonal edges. -/
namespace FiniteRange.Games
noncomputable section

theorem bernoulli_benchmark :
    ∃ v, DensityConclusion (uniformLabels (Site 2)) benchmarkMoves densityField v :=
  density_limits verticalStep horizontalStep benchmark_axes_independent densityField
    densityField_standing densityField_unit
    (fun ω x i j _ _ h => densityField_mono ω h x i j)
    benchmarkMoves_length benchmarkMoveSpan_top horizontalStep benchmark_two_cosets

theorem diagonal_edge_benchmark :
    ∃ v, DensityConclusion edgeLabelLaw edgeMoves edgeDensityField v :=
  density_limits horizontalStep verticalStep edge_axes_independent edgeDensityField
    edgeDensity_standing edgeDensityField_unit edgeDensityField_mono
    edgeMove_length edgeMoveSpan_top horizontalStep edge_two_cosets

end
end FiniteRange.Games
