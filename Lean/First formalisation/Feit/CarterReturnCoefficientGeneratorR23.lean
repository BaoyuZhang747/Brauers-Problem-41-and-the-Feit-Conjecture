import Feit.CarterReturnRationalGeneratorR23
import Feit.CarterPrincipalCoefficientRealizationR22

/-! The retained original Data supplies the generator law for its canonical
coefficient target. The source realization comes from the same Phi, and the
target is the existing construction. No generator-matching premise is supplied. -/
noncomputable section
namespace Feit.CarterReturnCoefficientGeneratorR23
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 ParabolicLeviProjectionR13
open CarterGammaCoxeterPresentationR17 PrincipalLineCoefficientTransportR21

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) (lam : C.levi J →* ℂˣ)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin 1 → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J)
      (C.representative u) l) = linearCharacterRepresentation lam l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))
  (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  (W :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
      (F.levi_map J)
      (CarterSourceFieldCharacterR15.representative_normalizes C
        (And.left (And.right (And.right (And.right (And.right hstruct)))))
        (hroot hstruct) J u hu)
    CarterExtremeFamilyReturnR18.FamilyReturn C hstruct hroot hlevi F J hJ u hu
      (linearCharacterRepresentation lam) (linearCharacterRepresentation_irreducible lam)
      Xi hext hB r horder hweyl)
  (data : CarterReturnRealizationDataR22.Data C hstruct hroot hlevi F J hJ u hu
    (linearCharacterRepresentation lam) (linearCharacterRepresentation_irreducible lam)
    Xi hext hB r horder hweyl W)
  (σ : ℂ ≃+* ℂ)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "R₂" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (linearCharacterRepresentation (coefficientLine lam σ))
    (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "mat" => matrix C (hBN) (hroot hstruct) (hg)
  (CarterConstructedLongestFactsR15.allBaseChoices C) J (linearCharacterRepresentation lam)
  (Sigma.fst data.core.shape) (Subtype.val (Sigma.fst (Sigma.snd data.core.shape)))
  (Subtype.property (Sigma.fst (Sigma.snd data.core.shape)))
local notation "alpha" => CarterReturnRationalRealizationR22.rationalRealization
  C hstruct hroot hlevi F J hJ u hu (linearCharacterRepresentation lam)
  (linearCharacterRepresentation_irreducible lam) Xi hext hB r horder hweyl W data

/-- The target acts on each generator by the existing transported original A. -/
theorem target_generator (i : data.core.shape.1) :
    RationalHeckeSemilinearR2.rationalAction (R₂)
        (CarterPrincipalCoefficientRealizationR22.targetRealization
          C (hg) J hJ lam σ _ (alpha))
        (CoxeterHeckePresentationR2.generator ℚ (mat) data.core.param i) =
      (CarterPrincipalCoefficientFamilyR21.transportedFamily
        C (hg) J hJ lam σ data.core.shape.1 data.core.A i).toLinearMap := by
  exact CarterPrincipalCoefficientRealizationR22.target_generator
    C (hg) J hJ lam σ data.core.shape.1 (mat) data.core.param (alpha) data.core.A
    (fun j => CarterReturnRationalGeneratorR23.rationalAction_generator_value
      C hstruct hroot hlevi F J hJ u hu (linearCharacterRepresentation lam)
      (linearCharacterRepresentation_irreducible lam) Xi hext hB
      r horder hweyl W data j) i

end Feit.CarterReturnCoefficientGeneratorR23
