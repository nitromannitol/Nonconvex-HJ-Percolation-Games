import FiniteRange.Games.BenchmarkGeometry

/-! G3/G4: the two diagonal-move arrays have the same two parity
translates, and their real span is the entire plane. -/

namespace FiniteRange.Games

noncomputable section

theorem benchmarkMoveSpan_top : moveSpan benchmarkMoves=⊤ := by
  apply top_unique
  intro p _
  have hu : embed verticalStep∈moveSpan benchmarkMoves := by
    simpa [separatedAxes,benchmarkMoves] using separated_axes_mem_span verticalStep horizontalStep (0:Fin 2)
  have hv : embed horizontalStep∈moveSpan benchmarkMoves := by
    simpa [separatedAxes,benchmarkMoves] using separated_axes_mem_span verticalStep horizontalStep (1:Fin 2)
  have he : p=p 1 • embed verticalStep+p 0 • embed horizontalStep := by
    ext i
    fin_cases i <;> simp [embed,verticalStep,horizontalStep]
  rw [he]
  exact (moveSpan benchmarkMoves).add_mem ((moveSpan benchmarkMoves).smul_mem _ hu) ((moveSpan benchmarkMoves).smul_mem _ hv)

theorem edgeMoves_group_eq : moveGroup edgeMoves=moveGroup benchmarkMoves := by
  unfold moveGroup
  congr 1
  ext x
  constructor <;> rintro ⟨⟨i,j⟩,rfl⟩ <;> refine ⟨(j,i),?_⟩ <;>
    simp [edgeMoves,benchmarkMoves,separatedMoves,add_comm]

theorem edgeMoveSpan_top : moveSpan edgeMoves=⊤ := by
  rw [← benchmarkMoveSpan_top]
  unfold moveSpan
  congr 1
  ext x
  constructor <;> rintro ⟨⟨i,j⟩,rfl⟩ <;> refine ⟨(j,i),?_⟩ <;>
    simp [edgeMoves,benchmarkMoves,separatedMoves,add_comm]

theorem benchmark_two_cosets (x : Site 2) : x∈moveGroup benchmarkMoves ∨ x-horizontalStep∈moveGroup benchmarkMoves := by
  let G := moveGroup benchmarkMoves
  let a := x 0-x 1
  have hdiag : verticalStep+horizontalStep∈G := AddSubgroup.subset_closure ⟨(true,true),by simp [benchmarkMoves,separatedMoves,signed]⟩
  have htwice : (2:ℤ) • horizontalStep∈G := by
    have hh : -verticalStep+horizontalStep∈G := AddSubgroup.subset_closure ⟨(false,true),by simp [benchmarkMoves,separatedMoves,signed]⟩
    have h := G.add_mem hdiag hh
    convert h using 1
    abel
  let b := (a/2) • ((2:ℤ) • horizontalStep)+x 1 • (verticalStep+horizontalStep)
  have hb : b∈G := G.add_mem (G.zsmul_mem htwice _) (G.zsmul_mem hdiag _)
  have ha : a%2=0 ∨ a%2=1 := by
    have h₁ := Int.emod_nonneg a (by norm_num : (2:ℤ)≠0)
    have h₂ := Int.emod_lt_of_pos a (by norm_num : 0<(2:ℤ))
    omega
  have he : x=b+(a%2) • horizontalStep := by
    funext i
    fin_cases i
    · simp [b,horizontalStep,verticalStep]
      dsimp [a]
      omega
    · simp [b,horizontalStep,verticalStep]
  rcases ha with h|h
  · left
    rw [he,h,zero_zsmul,add_zero]
    exact hb
  · right
    rw [he,h,one_zsmul,add_sub_cancel_right]
    exact hb

theorem edge_two_cosets (x : Site 2) : x∈moveGroup edgeMoves ∨ x-horizontalStep∈moveGroup edgeMoves := by
  rw [edgeMoves_group_eq]
  exact benchmark_two_cosets x

end
end FiniteRange.Games
