import Lake
open Lake DSL

package FiniteRange where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "81a5d257c8e410db227a6665ed08f64fea08e997"

@[default_target]
lean_lib FiniteRange where
  globs := #[.andSubmodules `FiniteRange]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

/-- The comparator pairs: Mathlib-only restatements of the main theorems
(`FiniteRangeAudit/*/Challenge.lean`) and their solutions. Not a default target. -/
lean_lib FiniteRangeAudit where
  globs := #[.submodules `FiniteRangeAudit]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]
