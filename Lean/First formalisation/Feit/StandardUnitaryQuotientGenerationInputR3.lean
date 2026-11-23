import Feit.StandardSpecialUnitaryAutomorphismsR3
import Feit.CenterQuotientAutomorphisms

/-! A transparent universal published input for the actual projective
identity-Gram special unitary group. Kleidman--Liebeck (1990), Theorem
2.1.4, printed16/PDF26, and Section2.3 (2.3.1)--(2.3.4), Propositions
2.3.4--2.3.5, printed23--24/PDF33--34, give the quotient generation by
actual GU conjugations and actual coefficient automorphisms.

The quadratic extension, matrix dimension, perfectness and simplicity of
the actual whole-center quotient are explicit. The generated subgroup
and quotient action are already constructed. There is no inhabitant,
axiom, staircase, pair stabilizer, character or supplement conclusion.
Exact reference review: resume3-classical-automorphism-reference-review.json,
SHA256 b215866f9c9952ef7fa28beaa7c386656df825bc89ae0d9489ac3f70352bedcb. -/

noncomputable section
namespace Feit.StandardUnitaryQuotientGenerationInputR3
open CenteredStandardSpecialUnitaryR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2) (n : ℕ)

abbrev SU := standardSU F K hquad n

abbrev centralQuotient := SU F K hquad n ⧸ Subgroup.center (SU F K hquad n)

/-- Actual descent through the whole center of the actual standard SU. -/
def quotientAutomorphismHom : MulAut (SU F K hquad n) →*
    MulAut (centralQuotient F K hquad n) :=
  CenterQuotientAutomorphisms.automorphismHom
    (QuotientGroup.mk' (Subgroup.center (SU F K hquad n)))
      (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _)

theorem quotientAutomorphismHom_projection (α : MulAut (SU F K hquad n)) (g : SU F K hquad n) :
    quotientAutomorphismHom F K hquad n α
      (QuotientGroup.mk' (Subgroup.center (SU F K hquad n)) g) =
        QuotientGroup.mk' (Subgroup.center (SU F K hquad n)) (α g) :=
  CenterQuotientAutomorphisms.automorphismHom_projection _ _ _ α g

/-- A general standard-object literature input, with no inhabitant.
Finiteness of K follows from the actual finite base and quadratic dimension.
The simple-quotient hypothesis excludes PSU3(2); n>=3 excludes rank two. -/
def QuotientGenerationInput : Prop :=
  ∀ (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2) (n : ℕ)
    [Group.IsPerfect (SU F K hquad n)] [IsSimpleGroup (centralQuotient F K hquad n)],
    3 ≤ n →
      (StandardSpecialUnitaryAutomorphismsR3.generated F K hquad n).map
        (quotientAutomorphismHom F K hquad n) = ⊤

end Feit.StandardUnitaryQuotientGenerationInputR3
