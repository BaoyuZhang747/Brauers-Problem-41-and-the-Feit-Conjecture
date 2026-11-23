import Feit.E6TwistedCuspidalLambdaR46
import Feit.MatchedTensorNormal
import Feit.E6TwistedTwoOriginalMatchedR45

/-! Twisted E6 Step 4: GM 2.3.14 concerns the restriction of the actual
unipotent tau. The quadratic line is trivial on the unipotent-generated
subgroup. The same projection/lift square therefore gives irreducibility
of the constructed inflated lambda on that subgroup, and hence supplies
the exact hJ input of the original matched construction. Neither that
lambda restriction nor the desired matched conclusion is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6TwistedCuspidalLowerRestrictionR46
open E6TwistedCuspidalLambdaR46 E6TwistedTwoOriginalMatchedR45

theorem original_lambda_restriction
    {L P J : Type} [Group L] [Finite L] [Group P] [Finite P]
    [Group J] [Finite J]
    (projection : P →* L) (hprojection : Function.Surjective projection)
    (line : L →* ℚˣ) (tau : Irr L) (iP : J →* P) (iL : J →* L)
    (hsquare : ∀ j, projection (iP j) = iL j)
    (hline : ∀ j, line (iL j) = 1)
    (hGM : Representation.IsIrreducible (tau.realization.representation.comp iL)) :
    Representation.IsIrreducible
      ((lambda projection hprojection line tau).realization.representation.comp iP) := by
  letI : Representation.IsIrreducible (tau.realization.representation.comp iL) := hGM
  apply MatchedTensorNormal.isIrreducible_of_character_eq
    (tau.realization.representation.comp iL)
  funext j
  change tau.realization.character (iL j) =
    (lambda projection hprojection line tau).realization.character (iP j)
  rw [tau.realization_character,
    (lambda projection hprojection line tau).realization_character,
    lambda_apply, hsquare, hline, Units.val_one, Rat.cast_one, one_mul]

theorem original_lower_map_restriction
    {A L : Type} [Group A] [Finite A] [Group L] [Finite L]
    (D H S : Subgroup A) (hSD : S ≤ D)
    (projection : D.subgroupOf H →* L) (hprojection : Function.Surjective projection)
    (line : L →* ℚˣ) (tau : Irr L) (U : Subgroup L)
    (iU : U →* (S ⊓ H : Subgroup A))
    (hsquare : ∀ u, projection (lowerMap D H S hSD (iU u)) = (u : L))
    (hline : ∀ u : U, line (u : L) = 1)
    (hGM : Representation.IsIrreducible (tau.realization.representation.comp U.subtype)) :
    Representation.IsIrreducible
      (((lambda projection hprojection line tau).realization.representation.comp
        (lowerMap D H S hSD)).comp iU) :=
  original_lambda_restriction projection hprojection line tau
    ((lowerMap D H S hSD).comp iU) U.subtype hsquare hline hGM

end Feit.E6TwistedCuspidalLowerRestrictionR46
