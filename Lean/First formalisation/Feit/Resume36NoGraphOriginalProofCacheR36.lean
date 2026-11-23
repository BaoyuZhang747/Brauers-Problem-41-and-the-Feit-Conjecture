import Lean

open Lean

namespace NoGraphOriginalInheritedContextR36

/-- This local environment cache stores only closed proof terms and the exact
universe parameters inherited from the genuine Fiber theorem. It adds no constants,
is not serialized to an olean, and never reconstructs the selected witnesses. -/
structure CachedOriginalBranch where
  unitary : Bool
  levelParams : List Name
  proofs : Array Expr
  deriving Inhabited

initialize originalProofCache : EnvExtension (Array CachedOriginalBranch) ←
  registerEnvExtension (pure #[]) (asyncMode := .local)

end NoGraphOriginalInheritedContextR36
