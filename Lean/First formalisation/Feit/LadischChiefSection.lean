import Feit.LadischChiefAction

/-! Public structural properties of the actual replacement chief quotient. -/

namespace Feit.SolvableResidualChiefFactor.Data

variable {G A : Type} [Group G] [Finite G] [Group A] [Finite A]
  (E : SolvableResidualChiefFactor.Data G)
  {η₀ : OrdinaryIrreducibleCharacter E.Z}
  {Z : Subgroup A} [Z.Normal] {η : OrdinaryIrreducibleCharacter Z}
  (D : LadischReplacement.Data E.Z η₀ Z η)

theorem replacementSection_perfect :
    Group.IsPerfect (E.replacementUpper D ⧸ Z.subgroupOf (E.replacementUpper D)) :=
  ReplacementQuotients.correspondingSection_perfect E.Z Z D.quotientEquiv (solvableResidual G)

theorem replacementSection_centerless :
    Subgroup.center (E.replacementUpper D ⧸ Z.subgroupOf (E.replacementUpper D)) = ⊥ :=
  ReplacementChiefTransitivity.section_centerless E.factor_nonabelian E.Z
    (solvableResidual G) Z D.quotientEquiv E.quotientEquiv

end Feit.SolvableResidualChiefFactor.Data
