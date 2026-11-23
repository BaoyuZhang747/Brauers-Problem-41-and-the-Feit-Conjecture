import Feit.StandardLinearQuotientGenerationInputR3

/-! Generation of the actual SL automorphism group, conditional on the
reviewed general quotient-image input. Faithfulness of descent through
the whole center is the existing proved perfect-group theorem.
The input has no inhabitant in this file. -/

noncomputable section
namespace Feit.StandardLinearGenerationR3
open StandardLinearQuotientGenerationInputR3

variable (hKL : QuotientGenerationInput) (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [Finite K] [Algebra (ZMod p) K]
    (n : Type) [Fintype n] [DecidableEq n] [Group.IsPerfect (SL K n)]
    [IsSimpleGroup (centralQuotient K n)]

include hKL in
theorem generated_eq_top (hn : 3 ≤ Fintype.card n) :
    StandardLinearAutomorphismsR3.generated K n p = ⊤ := by
  have hmap := hKL p K n hn
  have hinj : Function.Injective (quotientAutomorphismHom K n) :=
    CenterQuotientAutomorphisms.automorphismHom_injective _ _ _
  apply top_unique
  intro α _
  have hα : quotientAutomorphismHom K n α ∈
      (StandardLinearAutomorphismsR3.generated K n p).map (quotientAutomorphismHom K n) := by
    rw [hmap]
    exact Subgroup.mem_top _
  obtain ⟨β, hβ, he⟩ := hα
  exact (hinj he) ▸ hβ

end Feit.StandardLinearGenerationR3
