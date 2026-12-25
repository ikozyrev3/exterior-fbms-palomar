module
import Lake
open Lake DSL
package "PalomarRealization" where
  leanOptions := #[⟨`pp.unicode.fun, true⟩]
require "leanprover-community" / "mathlib" @ git "v4.35.0"
@[default_target]
lean_lib SteklovLean where
  roots := #[`SteklovLean.Palomar.Realization.Solution]
  globs := #[.submodules `SteklovLean]
