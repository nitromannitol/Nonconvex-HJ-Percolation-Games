import FiniteRange.Games.GeneralCone

/-! H1/S5: if the symbol has no unit zero in the move span,
its bounded level sets are bounded. -/

namespace FiniteRange.Games
noncomputable section
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}

theorem symbol_nonvanishing_escape (q : I→J→Site d) (rule : Rule)
    (hz : ∀ p∈moveSpan q, ‖p‖=1 → symbol q rule p≠0) (A : ℝ) :
    ∃ R>0, ∀ p∈moveSpan q, |symbol q rule p|≤A → ‖p‖<R := by
  let E := ↥(moveSpan q)
  let σ := fun (p : E) => symbol q rule p.val
  obtain ⟨R,hR,hcover⟩ := compact_escape_cover σ (fun (_ : Unit) (_ : E) => 0)
    ((symbol_continuous q rule).comp continuous_subtype_val)
    (fun _ => continuous_const)
    (fun p t ht => symbol_homogeneous q rule p.val ht)
    (fun _ _ _ _ => by simp)
    (fun p hp hσ => (hz p.val p.property hp hσ).elim) A 1
  refine ⟨R,hR,fun p hp hs => ?_⟩
  by_contra! h
  obtain ⟨_,hh⟩ := hcover ⟨p,hp⟩ h hs
  norm_num at hh

end
end FiniteRange.Games
