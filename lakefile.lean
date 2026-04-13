import Lake
-- Lake configuration for zkml-sumcheck-lean
--
-- Depends on:
--   * Mathlib4 -- ring theory, polynomial library, Finset/Fintype,
--     polynomial root bounds, finite field basics.
--   * kan-tactics -- proof tactic library (local sibling directory).
--
-- autoImplicit is disabled project-wide to avoid accidental
-- free-variable introduction.
open Lake DSL

package ZkmlSumcheck where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib ZkmlSumcheck where
  srcDir := "."

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "c290b55c6ec09dd4a2afce6d695b90c6d8ec16fb"

require «kan-tactics» from ".." / "kan-tactics"
