import Feit.StandardLinearFieldGeneratorsR3
import Feit.CenterQuotientAutomorphisms

/-! A transparent universal published input for the actual projective
special linear group. Kleidman--Liebeck (1990), Proposition 2.1.4,
printed page 16, together with the concrete linear generators in
Section 2.2, printed page 21, supplies this quotient-image statement.

The subgroup is the literal closure of GL conjugations, coefficient
automorphisms and inverse transpose, and its quotient action is the
proved descent through the actual whole center. The conservative matrix-dimension,
perfectness and simple-central-quotient hypotheses are explicit. There
is no inhabitant, axiom, staircase, pair stabilizer or character claim.
Exact reference review: resume3-classical-automorphism-reference-review.json,
SHA256 b215866f9c9952ef7fa28beaa7c386656df825bc89ae0d9489ac3f70352bedcb. -/

noncomputable section
namespace Feit.StandardLinearQuotientGenerationInputR3

variable (K n : Type) [Field K] [Fintype n] [DecidableEq n]

abbrev SL := Matrix.SpecialLinearGroup n K

abbrev centralQuotient := SL K n ⧸ Subgroup.center (SL K n)

/-- The literal action on the quotient by the whole center. -/
def quotientAutomorphismHom : MulAut (SL K n) →* MulAut (centralQuotient K n) :=
  CenterQuotientAutomorphisms.automorphismHom (QuotientGroup.mk' (Subgroup.center (SL K n)))
    (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _)

theorem quotientAutomorphismHom_projection (α : MulAut (SL K n)) (g : SL K n) :
    quotientAutomorphismHom K n α (QuotientGroup.mk' (Subgroup.center (SL K n)) g) =
      QuotientGroup.mk' (Subgroup.center (SL K n)) (α g) :=
  CenterQuotientAutomorphisms.automorphismHom_projection _ _ _ α g

/-- General finite-field standard generation on the actual central
quotient. `IsSimpleGroup` includes nontriviality. No inhabitant is supplied. -/
def QuotientGenerationInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Finite K] [Algebra (ZMod p) K]
    (n : Type) [Fintype n] [DecidableEq n] [Group.IsPerfect (SL K n)]
    [IsSimpleGroup (centralQuotient K n)],
    3 ≤ Fintype.card n →
      (StandardLinearAutomorphismsR3.generated K n p).map (quotientAutomorphismHom K n) = ⊤

end Feit.StandardLinearQuotientGenerationInputR3
