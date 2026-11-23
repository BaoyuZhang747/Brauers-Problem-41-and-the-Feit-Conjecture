import Feit.CarterReturnComparisonRangeR23
import Feit.CyclicComplexComparisonInjectiveR23
import Feit.LinearRangeRepresentationTransportR23
import Feit.CarterPrincipalCoefficientRangeCharacterR22

/-! The SAME constituent map identifies its carrier with the literal retained
Phi primitive range. Transport the supplied Reta along that map, then apply
the canonical coefficient extension. No extension or rational index is chosen. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterReturnComparisonCharacterR23
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 ParabolicLeviProjectionR13
open CarterGammaCoxeterPresentationR17 CarterReturnRationalRealizationR22
open PrincipalLineCoefficientTransportR21
open CyclicLiftFiniteCyclotomicModelR16 StandardMatrixProductCornerR2
open RepresentationIdempotentCornerR2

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
      (C.representative u) l) = (linearCharacterRepresentation lam) l)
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
      C hstruct hroot hlevi F J hJ u hu (linearCharacterRepresentation lam) (linearCharacterRepresentation_irreducible lam) Xi hext hB r horder hweyl)
  (data : CarterReturnRealizationDataR22.Data
    C hstruct hroot hlevi F J hJ u hu (linearCharacterRepresentation lam) (linearCharacterRepresentation_irreducible lam) Xi hext hB r horder hweyl W)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (linearCharacterRepresentation lam) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "mat" => matrix C (hBN) (hroot hstruct) (hg)
  (CarterConstructedLongestFactsR15.allBaseChoices C) J (linearCharacterRepresentation lam) (Sigma.fst data.core.shape)
  (Subtype.val (Sigma.fst (Sigma.snd data.core.shape)))
  (Subtype.property (Sigma.fst (Sigma.snd data.core.shape)))

local notation "K" => FiniteCyclotomicRealisation.field
  (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB)
local notation "rhoK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "cmp" => CarterFiniteModelCommutantR18.comparison
  C J F.phi (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB (hg) hJ
local notation "alphaK" => HeckeRationalActionRecognitionR18.rationalEquiv
  (K) (mat) data.core.param (RK) data.realizations.Psi
local notation "alphaC" => rationalRealization C hstruct hroot hlevi F J hJ u hu
  (linearCharacterRepresentation lam) (linearCharacterRepresentation_irreducible lam) Xi hext hB r horder hweyl W data

local notation "E" => CarterFiniteModelGeneratorComparisonR18.comparison
  C J F.phi (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB (hg) hJ
local notation "eLower" => Representation.Equiv.symm
  (lowerComparison F.phi (C.levi J) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB)

local instance originalAsModuleAddCommGroup : AddCommGroup (Representation.asModule (RK)) :=
  Submodule.addCommGroup («R» := K) (M := G → Fin 1 → K)
    (Representation.coindV (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))))

/-- The equivalence induced by the already fixed q and its actual Phi image. -/
def rangeEquiv
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (eA : CoxeterHeckePresentationR2.Algebra ℚ mat data.core.param ≃ₐ[ℚ]
      MatrixProduct («K» := ℚ) n) (i : ι) (j : n i)
    {Vη VηC : Type*} [AddCommGroup Vη] [Module K Vη]
    [AddCommGroup VηC] [Module ℂ VηC]
    (t : Vη ≃ₗ[K] LinearMap.range
      (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j).toLinearMap)
    (eEta : VηC ≃ₗ[ℂ] ℂ ⊗[K] Vη) :
    VηC ≃ₗ[ℂ] (LinearMap.range (RationalHeckeCornerR2.rationalImage n eA (R) (alphaC) i j).toLinearMap) :=
  LinearRangeRepresentationTransportR23.rangeEquiv
    (CyclicComplexGeneratorPowerR23.comparisonMap
      ((LinearMap.range (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j).toLinearMap).subtype.comp t.toLinearMap) eEta (E)) (CyclicComplexComparisonInjectiveR23.range_comparisonMap_injective
      (LinearMap.range (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j).toLinearMap) t eEta (E))
    (LinearMap.range (RationalHeckeCornerR2.rationalImage n eA (R) (alphaC) i j).toLinearMap)
    (CarterReturnComparisonRangeR23.comparisonMap_range
      C hstruct hroot hlevi F J hJ u hu (linearCharacterRepresentation lam)
      (linearCharacterRepresentation_irreducible lam) Xi hext hB r horder hweyl W data n eA i j t eEta)

theorem rangeEquiv_value
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (eA : CoxeterHeckePresentationR2.Algebra ℚ mat data.core.param ≃ₐ[ℚ]
      MatrixProduct («K» := ℚ) n) (i : ι) (j : n i)
    {Vη VηC : Type*} [AddCommGroup Vη] [Module K Vη]
    [AddCommGroup VηC] [Module ℂ VηC]
    (t : Vη ≃ₗ[K] LinearMap.range
      (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j).toLinearMap)
    (eEta : VηC ≃ₗ[ℂ] ℂ ⊗[K] Vη) (x : VηC) :
    ((rangeEquiv C hstruct hroot hlevi F J hJ u hu lam Xi hext hB r horder hweyl W data n eA i j t eEta) x).val =
      (CyclicComplexGeneratorPowerR23.comparisonMap
      ((LinearMap.range (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j).toLinearMap).subtype.comp t.toLinearMap) eEta (E)) x := rfl

/-- The same supplied representation on its literal retained-Phi range. -/
def rangeRepresentation
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (eA : CoxeterHeckePresentationR2.Algebra ℚ mat data.core.param ≃ₐ[ℚ]
      MatrixProduct («K» := ℚ) n) (i : ι) (j : n i)
    {Vη VηC : Type*} [AddCommGroup Vη] [Module K Vη]
    [AddCommGroup VηC] [Module ℂ VηC]
    (t : Vη ≃ₗ[K] LinearMap.range
      (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j).toLinearMap)
    (eEta : VηC ≃ₗ[ℂ] ℂ ⊗[K] Vη)
    {L : Type*} [Group L] (Reta : Representation ℂ L VηC) :
    Representation ℂ L (LinearMap.range (RationalHeckeCornerR2.rationalImage n eA (R) (alphaC) i j).toLinearMap) :=
  (rangeEquiv C hstruct hroot hlevi F J hJ u hu lam Xi hext hB r horder hweyl W data n eA i j t eEta).conjRingEquiv.toMonoidHom.comp Reta

theorem coefficient_character
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (eA : CoxeterHeckePresentationR2.Algebra ℚ mat data.core.param ≃ₐ[ℚ]
      MatrixProduct («K» := ℚ) n) (i : ι) (j : n i)
    {Vη VηC : Type*} [AddCommGroup Vη] [Module K Vη]
    [AddCommGroup VηC] [Module ℂ VηC]
    (t : Vη ≃ₗ[K] LinearMap.range
      (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j).toLinearMap)
    (eEta : VηC ≃ₗ[ℂ] ℂ ⊗[K] Vη)
    (σ : ℂ ≃+* ℂ) {L : Type*} [Group L]
    (Reta : Representation ℂ L VηC) (a : L) :
    Representation.character (k := ℂ)
      (V := LinearMap.range (Representation.IntertwiningMap.toLinearMap
        (RationalHeckeCornerR2.rationalImage n eA
          (Representation.coind (Subgroup.subtype (C.parabolic b J))
            (MonoidHom.comp (linearCharacterRepresentation (coefficientLine lam σ))
              (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))))
          (CarterPrincipalCoefficientRealizationR22.targetRealization
            C (hg) J hJ lam σ (CoxeterHeckePresentationR2.Algebra ℚ (mat) data.core.param)
            (alphaC)) i j)))
      (CarterPrincipalCoefficientRangeExtensionR22.rangeExtension
        C (hg) J hJ lam σ n eA (alphaC) i j
        (rangeRepresentation C hstruct hroot hlevi F J hJ u hu lam Xi hext hB r horder hweyl W data n eA i j t eEta Reta)) a =
      σ (Representation.character (k := ℂ) Reta a) := by
  have hc := LinearRangeRepresentationTransportR23.transport_character
    (CyclicComplexGeneratorPowerR23.comparisonMap
      ((LinearMap.range (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j).toLinearMap).subtype.comp t.toLinearMap) eEta (E)) (CyclicComplexComparisonInjectiveR23.range_comparisonMap_injective
      (LinearMap.range (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j).toLinearMap) t eEta (E))
    (LinearMap.range (RationalHeckeCornerR2.rationalImage n eA (R) (alphaC) i j).toLinearMap)
    (CarterReturnComparisonRangeR23.comparisonMap_range
      C hstruct hroot hlevi F J hJ u hu (linearCharacterRepresentation lam)
      (linearCharacterRepresentation_irreducible lam) Xi hext hB r horder hweyl W data n eA i j t eEta) Reta
  have ht := CarterPrincipalCoefficientRangeCharacterR22.rangeExtension_character
    C (hg) J hJ lam σ n eA (alphaC) i j
    (rangeRepresentation C hstruct hroot hlevi F J hJ u hu lam Xi hext hB r horder hweyl W data n eA i j t eEta Reta) a
  exact ht.trans (congrArg σ (congrFun hc a))

end Feit.CarterReturnComparisonCharacterR23
