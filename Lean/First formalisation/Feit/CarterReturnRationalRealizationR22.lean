import Feit.CarterReturnRealizationDataR22
import Feit.HeckeRationalActionRecognitionR18

/-! Construct the rational source realization from the SAME retained complex
Phi. Parameter normalization transports the whole algebra-equivalence type.
No source realization or family is chosen anew: the supplied Data still stores
its original Psi and complete scalar-extension square. -/
noncomputable section
open scoped TensorProduct
namespace Feit.CarterReturnRationalRealizationR22
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 ParabolicLeviProjectionR13
open CarterGammaCoxeterPresentationR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J)
      (C.representative u) l) = rho l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))
  (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  (W :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
      (F.levi_map J)
      (CarterSourceFieldCharacterR15.representative_normalizes C
        (And.left (And.right (And.right (And.right (And.right hstruct)))))
        (hroot hstruct) J u hu)
    CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl)
  (data : CarterReturnRealizationDataR22.Data
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl W)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp rho (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "mat" => matrix C (hBN) (hroot hstruct) (hg)
  (CarterConstructedLongestFactsR15.allBaseChoices C) J rho (Sigma.fst data.core.shape)
  (Subtype.val (Sigma.fst (Sigma.snd data.core.shape)))
  (Subtype.property (Sigma.fst (Sigma.snd data.core.shape)))

/-- Normalize only the rational parameter family of the stored Phi. -/
def complexPresentation :
    CoxeterHeckePresentationR2.Algebra ℂ mat
      (fun i => algebraMap ℚ ℂ (data.core.param i)) ≃ₐ[ℂ]
        Representation.IntertwiningMap (R) (R) := by
  let K := FiniteCyclotomicRealisation.field
    (CyclicLiftFiniteCyclotomicModelR16.model
      F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)
  let Phi₀ : CoxeterHeckePresentationR2.Algebra ℂ mat
      (fun i : data.core.shape.1 => algebraMap K ℂ (data.core.param i : K)) ≃ₐ[ℂ]
        Representation.IntertwiningMap (R) (R) := data.realizations.Phi
  have hparam :
      (fun i : data.core.shape.1 => algebraMap K ℂ (data.core.param i : K)) =
        (fun i : data.core.shape.1 => algebraMap ℚ ℂ (data.core.param i)) :=
    funext fun i => (map_ratCast (algebraMap K ℂ) (data.core.param i)).trans
      (eq_ratCast (algebraMap ℚ ℂ) (data.core.param i)).symm
  rw [← hparam]
  exact Phi₀

/-- The source rational realization is constructed, not supplied. -/
def rationalRealization :
    ℂ ⊗[ℚ] CoxeterHeckePresentationR2.Algebra ℚ mat data.core.param ≃ₐ[ℂ]
      Representation.IntertwiningMap (R) (R) :=
  HeckeRationalActionRecognitionR18.rationalEquiv ℂ mat data.core.param (R)
    (complexPresentation C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W data)

theorem rationalRealization_tmul (c : ℂ)
    (x : CoxeterHeckePresentationR2.Algebra ℚ mat data.core.param) :
    rationalRealization C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
        r horder hweyl W data (c ⊗ₜ[ℚ] x) =
      c • complexPresentation C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
        r horder hweyl W data
        (HeckeScalarExtensionR18.coefficientMap ℚ ℂ mat data.core.param x) := by
  change complexPresentation C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W data (HeckeScalarExtensionR18.scalarExtension ℚ ℂ mat
      data.core.param (c ⊗ₜ[ℚ] x)) = _
  rw [HeckeScalarExtensionR18.scalarExtension_tmul]
  exact (complexPresentation C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W data).toLinearMap.map_smul c
      (HeckeScalarExtensionR18.coefficientMap ℚ ℂ mat data.core.param x)

theorem rationalRealization_generator (i : data.core.shape.1) :
    rationalRealization C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
        r horder hweyl W data
        (1 ⊗ₜ[ℚ] CoxeterHeckePresentationR2.generator ℚ mat data.core.param i) =
      complexPresentation C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
        r horder hweyl W data (CoxeterHeckePresentationR2.generator ℂ mat
          (fun j => algebraMap ℚ ℂ (data.core.param j)) i) := by
  change complexPresentation C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W data (HeckeScalarExtensionR18.scalarExtension ℚ ℂ mat
      data.core.param (1 ⊗ₜ[ℚ] CoxeterHeckePresentationR2.generator ℚ mat data.core.param i)) = _
  rw [HeckeScalarExtensionR18.scalarExtension_generator]

end Feit.CarterReturnRationalRealizationR22
