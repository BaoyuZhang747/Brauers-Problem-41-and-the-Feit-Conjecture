import Feit.CarterPrincipalCoefficientRealizationR22
import Feit.RationalRangeCoefficientExtensionR22
import Feit.CyclicAutomorphismRepresentationR14

/-! The SAME original principal-line range extension has a constructed
coefficient target, at the same rational splitting and matrix index. Its
generator is the actual corrected operator for coefficient-transformed Xi,
the same z, and the SAME supported inverse B. No rational inverse preimage or
geometric identification of the coefficient-transformed source is supplied. -/

noncomputable section
open scoped TensorProduct
namespace Feit.CarterPrincipalCoefficientRangeExtensionR22
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open ParabolicLeviProjectionR13 PrincipalLineCoefficientTransportR21
open CarterPrincipalCoefficientCorrectedR21 CarterPrincipalCoefficientRealizationR22
open RationalHeckeCornerR2 MatrixComponentRangeR14 StandardMatrixProductCornerR2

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
local notation "V₂" => coindV (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (linearCharacterRepresentation (coefficientLine lam σ)) π)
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

local notation "β" => targetRealization C hgeo J hJ lam σ H α
local notation "P₁" => rationalImage n eA R₁ α i j
local notation "P₂" => rationalImage n eA R₂ β i j
local notation "S₁" => LinearMap.range (Representation.IntertwiningMap.toLinearMap (P₁))
local notation "S₂" => LinearMap.range (Representation.IntertwiningMap.toLinearMap (P₂))

/-- The target extension is literal conjugation on the same rational range. -/
def rangeExtension {L : Type*} [Group L] (R : Representation ℂ L S₁) :
    Representation ℂ L S₂ :=
  RationalRangeCoefficientExtensionR22.extension n eA R₁ R₂ σ E
    (coindEquiv_right (Subgroup.subtype (C.parabolic b J)) π lam σ) α i j R

theorem rangeExtension_restrict {L : Type*} [Group L]
    (R : Representation ℂ L S₁) (inclusion : G →* L)
    (hR : ∀ g, R (inclusion g) = (P₁).range.toRepresentation g) (g : G) :
    rangeExtension C hgeo J hJ lam σ n eA α i j R (inclusion g) =
      (P₂).range.toRepresentation g :=
  RationalRangeCoefficientExtensionR22.extension_restrict n eA R₁ R₂ σ E
    (coindEquiv_right (Subgroup.subtype (C.parabolic b J)) π lam σ) α i j R inclusion hR g

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (u : D.W) (hu : C.imageSimple u J = J)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin 1 → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J) (C.representative u) l) =
      linearCharacterRepresentation lam l)

/-- Forward rational B transport and actual corrected covariance determine
the generator on the coefficient-transformed source, without a matching law. -/
theorem rangeExtension_generator
    (R : Representation ℂ (CyclicAutomorphismAmbient.Ambient F.phi) S₁)
    (B : (Matrix (n i) (n i) ℂ)ˣ) (b₀ : Matrix (n i) (n i) ℚ)
    (hB : B.val = b₀.map (algebraMap ℚ ℂ)) (z : ℚ) (Q : (Module.End ℂ V₁)ˣ)
    (hQ : Q.val = CarterOriginalCorrectedPeriodR16.corrected C hBN hroot hgeo
      F J hJ u hu (linearCharacterRepresentation lam) Xi hext z)
    (hgen : ∀ x : S₁,
      (R (CyclicAutomorphismRepresentationR14.generatorElement F.phi) x).val =
        Q.val (component n R₁ (matrixDecomposition n eA R₁ α) i B.inv x.val)) (y : S₂) :
    (rangeExtension C hgeo J hJ lam σ n eA α i j R
      (CyclicAutomorphismRepresentationR14.generatorElement F.phi) y).val =
    CarterOriginalCorrectedPeriodR16.corrected C hBN hroot hgeo F J hJ u hu
      (linearCharacterRepresentation (coefficientLine lam σ))
      (coefficientExtension F.phi (C.levi J) (C.representative u) σ Xi)
      (coefficientExtension_restrict F.phi (C.levi J) (C.representative u) σ Xi lam hext) z
      (component n R₂ (matrixDecomposition n eA R₂ β) i B.inv y.val) := by
  have hQt : ∀ x : V₁, E (Q.val x) = (targetUnit C hgeo J hJ lam σ Q).val (E x) := by
    intro x
    change E (Q.val x) = E (Q.val ((E).symm (E x)))
    rw [LinearEquiv.symm_apply_apply]
  have h := RationalRangeCoefficientExtensionR22.extension_generator n eA R₁ R₂ σ E
    (coindEquiv_right (Subgroup.subtype (C.parabolic b J)) π lam σ) α i j
    R (CyclicAutomorphismRepresentationR14.generatorElement F.phi) B b₀ hB
    Q.val (targetUnit C hgeo J hJ lam σ Q).val hQt hgen y
  rw [targetUnit_corrected C hgeo J hJ lam σ hBN hroot F u hu Xi hext z Q hQ] at h
  exact h

end Feit.CarterPrincipalCoefficientRangeExtensionR22
