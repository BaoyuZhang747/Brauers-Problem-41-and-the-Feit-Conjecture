import Feit.CarterPrincipalCoefficientRangeExtensionR22
import Feit.RationalRangeCoefficientCharacterR22

/-! The character of the SAME constructed principal-line range extension is
the coefficient transform of the original character. Finite dimensionality
comes from the actual finite-group coinduced carrier; no new field, rational
index, range equivalence, or extension is selected. -/

noncomputable section
open scoped TensorProduct
namespace Feit.CarterPrincipalCoefficientRangeCharacterR22
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open ParabolicLeviProjectionR13 PrincipalLineCoefficientTransportR21
open CarterPrincipalCoefficientRangeExtensionR22
open RationalHeckeCornerR2 StandardMatrixProductCornerR2

local instance (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
local instance (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv_symm σ

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : LeviGeometry C) (J : Finset I) (hJ : J ⊆ b.support)
  (lam : C.levi J →* ℂˣ) (σ : ℂ ≃+* ℂ)

local notation "π" => LeviSplit.projection (LeviGeometry.full hgeo b J hJ)
local notation "R₁" => coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (linearCharacterRepresentation lam) π)
local notation "R₂" => coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (linearCharacterRepresentation (coefficientLine lam σ)) π)
local notation "V₁" => coindV (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (linearCharacterRepresentation lam) π)
local notation "E" => coindEquiv (Subgroup.subtype (C.parabolic b J)) π lam σ

variable {H ι : Type*} [Ring H] [Algebra ℚ H] [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : H ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (α : ℂ ⊗[ℚ] H ≃ₐ[ℂ] IntertwiningMap
    (coind (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp (linearCharacterRepresentation lam)
        (LeviSplit.projection (LeviGeometry.full hgeo b J hJ))))
    (coind (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp (linearCharacterRepresentation lam)
        (LeviSplit.projection (LeviGeometry.full hgeo b J hJ)))))
  (i : ι) (j : n i)

local notation "P₁" => rationalImage n eA R₁ α i j
local notation "S₁" => LinearMap.range (Representation.IntertwiningMap.toLinearMap (P₁))
local notation "S₂" => LinearMap.range (Representation.IntertwiningMap.toLinearMap
  (rationalImage n eA R₂
    (CarterPrincipalCoefficientRealizationR22.targetRealization C hgeo J hJ lam σ H α) i j))

theorem rangeExtension_character {L : Type*} [Group L]
    (R : Representation ℂ L S₁) (a : L) :
    Representation.character (k := ℂ) (V := S₂)
      (rangeExtension C hgeo J hJ lam σ n eA α i j R) a =
      σ (Representation.character (k := ℂ) (V := S₁) R a) := by
  letI : FiniteDimensional ℂ (G → Fin 1 → ℂ) := inferInstance
  letI : FiniteDimensional ℂ V₁ := inferInstance
  exact RationalRangeCoefficientCharacterR22.extension_character n eA R₁ R₂ σ E
    (coindEquiv_right (Subgroup.subtype (C.parabolic b J)) π lam σ) α i j R a

end Feit.CarterPrincipalCoefficientRangeCharacterR22
