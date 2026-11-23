import Feit.CoefficientConstituentTransportR21
import Feit.CarterFieldRankOneTransportR14
import Feit.CarterPrincipalCoefficientPairsR21
import Feit.GaloisInduction

/-! Coefficient conjugation preserves the actual principal rank-one degree test
and Gamma. The same original local parabolic, Levi projection and Weyl wall
remain in every formula; neither the degree test nor Gamma equality is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPrincipalCoefficientGammaR21
open CarterSplitRootCarrierR14 PrincipalLineCoefficientTransportR21
open CarterPrincipalCoefficientPairsR21 CoefficientConstituentTransportR21

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (lam : C.levi J →* ℂˣ) (σ : ℂ ≃+* ℂ)

theorem rankOneCharacter_coefficient (base : P.Base) (a : I)
    (hK : insert a J ⊆ base.support) :
    rankOneCharacter C hgeo base J a hK
        (linearCharacterRepresentation (coefficientLine lam σ)) =
      fun g => σ (rankOneCharacter C hgeo base J a hK
        (linearCharacterRepresentation lam) g) := by
  unfold rankOneCharacter
  simp_rw [coefficient_character]
  funext g
  have hcoe : (σ.toRingHom : ℂ → ℂ) = (σ : ℂ → ℂ) := rfl
  simpa only [inducedCharacterFunctionOver_complex_eq, hcoe] using
    (map_inducedCharacterFunctionOver σ.toRingHom
      ((localParabolic C base J (insert a J)).subgroupOf (C.levi (insert a J)))
      (fun x => (linearCharacterRepresentation lam).character
        ((hgeo.local_split base J (insert a J) (Finset.subset_insert a J) hK).projection
          (localInclusion C base J (insert a J) x))) g).symm

theorem rankOne_pairing_coefficient (base : P.Base) (a : I)
    (hK : insert a J ⊆ base.support) (χ : Irr (C.levi (insert a J))) :
    characterInnerProduct (coefficientIrr σ χ : C.levi (insert a J) → ℂ)
        (rankOneCharacter C hgeo base J a hK
          (linearCharacterRepresentation (coefficientLine lam σ))) =
      σ (characterInnerProduct (χ : C.levi (insert a J) → ℂ)
        (rankOneCharacter C hgeo base J a hK (linearCharacterRepresentation lam))) := by
  rw [rankOneCharacter_coefficient]
  exact pairing_coefficient σ χ _

theorem unequalRankOneDegrees_coefficient_iff (base : P.Base) (a : I)
    (hK : insert a J ⊆ base.support) :
    unequalRankOneDegrees C hgeo base J a hK
        (linearCharacterRepresentation (coefficientLine lam σ)) ↔
      unequalRankOneDegrees C hgeo base J a hK (linearCharacterRepresentation lam) := by
  rw [unequalRankOneDegrees_iff, unequalRankOneDegrees_iff,
    rankOneCharacter_coefficient]
  exact unequal_coefficient_iff σ _

theorem Gamma_coefficient :
    Gamma C hgeo longest J (linearCharacterRepresentation (coefficientLine lam σ)) =
      Gamma C hgeo longest J (linearCharacterRepresentation lam) := by
  ext a
  simp only [Gamma, Set.mem_setOf_eq, pairStabilizes_coefficient_iff,
    unequalRankOneDegrees_coefficient_iff]

theorem relativeGamma_coefficient :
    relativeGamma C hgeo longest J
        (linearCharacterRepresentation (coefficientLine lam σ)) =
      relativeGamma C hgeo longest J (linearCharacterRepresentation lam) := by
  unfold relativeGamma
  rw [Gamma_coefficient]

theorem positiveRelativeGamma_coefficient :
    positiveRelativeGamma C hgeo longest J
        (linearCharacterRepresentation (coefficientLine lam σ)) =
      positiveRelativeGamma C hgeo longest J (linearCharacterRepresentation lam) := by
  unfold positiveRelativeGamma
  rw [Gamma_coefficient]

end Feit.CarterPrincipalCoefficientGammaR21
