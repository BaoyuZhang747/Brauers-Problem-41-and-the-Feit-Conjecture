import Feit.CarterReturnComparisonCharacterR23
import Feit.CarterFiniteModelComparisonActionR23
import Feit.LinearRangeRestrictionTransportR23

/-! The SAME retained-Phi range representation has the original normal
restriction. The representation equivalences and restriction equality below
are precisely fixed constituent-witness data; the comparison intertwining
law is derived, not supplied. No extension or range is reselected. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterReturnComparisonNormalR23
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

/-- The canonical module on the fixed primitive range is shared by all
representation-equivalence projections and applications below. -/
local instance originalPrimitiveModule
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (eA : CoxeterHeckePresentationR2.Algebra ℚ mat data.core.param ≃ₐ[ℚ]
      MatrixProduct («K» := ℚ) n) (i : ι) (j : n i) :
    Module K
      (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j).range.toSubmodule :=
  Submodule.module («R» := K)
    (M := Representation.coindV (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp (rhoK)
        (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))))
    (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j).range.toSubmodule

theorem rangeRepresentation_restrict
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (eA : CoxeterHeckePresentationR2.Algebra ℚ mat data.core.param ≃ₐ[ℚ]
      MatrixProduct («K» := ℚ) n) (i : ι) (j : n i)
    {Vη VηC : Type*} [AddCommGroup Vη] [Module K Vη]
    [AddCommGroup VηC] [Module ℂ VηC]
    (tau : Representation K G Vη) (eta : Representation ℂ G VηC)
    (t : Representation.Equiv tau
      (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j).range.toRepresentation)
    (eEta : Representation.Equiv eta (IntegralReduction.baseChange (k := ℂ) tau))
    {L : Type*} [Group L] (Reta : Representation ℂ L VηC)
    (inclusion : G →* L) (hReta : ∀ g, Reta (inclusion g) = eta g) (g : G) :
    CarterReturnComparisonCharacterR23.rangeRepresentation
      C hstruct hroot hlevi F J hJ u hu lam Xi hext hB r horder hweyl W data
      n eA i j t.toLinearEquiv eEta.toLinearEquiv Reta (inclusion g) =
      (RationalHeckeCornerR2.rationalImage n eA (R) (alphaC) i j).range.toRepresentation g := by
  have hq : ∀ (a : G) (x : VηC),
      CyclicComplexGeneratorPowerR23.comparisonMap
        (CyclicComplexComparisonInjectiveR23.rangeMap
          (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j).range.toSubmodule
          t.toLinearEquiv) eEta.toLinearEquiv (E) (Reta (inclusion a) x) =
      R a (CyclicComplexGeneratorPowerR23.comparisonMap
        (CyclicComplexComparisonInjectiveR23.rangeMap
          (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j).range.toSubmodule
          t.toLinearEquiv) eEta.toLinearEquiv (E) x) := by
    intro a x
    have hpoint : Reta (inclusion a) x = eta a x :=
      LinearMap.congr_fun (hReta a) x
    have hqpoint := congrArg
      (CyclicComplexGeneratorPowerR23.comparisonMap
        (CyclicComplexComparisonInjectiveR23.rangeMap
          (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j).range.toSubmodule
          t.toLinearEquiv) eEta.toLinearEquiv (E)) hpoint
    exact hqpoint.trans (CarterFiniteModelComparisonActionR23.comparisonMap_intertwines
      C J F.phi (C.representative u) (linearCharacterRepresentation lam) Xi hext
      (linearCharacterRepresentation_irreducible lam) hB (hg) hJ tau eta
      (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j).range t eEta a x)
  exact LinearRangeRestrictionTransportR23.transport_restrict (R)
    (RationalHeckeCornerR2.rationalImage n eA (R) (alphaC) i j).range
    (CyclicComplexGeneratorPowerR23.comparisonMap
      (CyclicComplexComparisonInjectiveR23.rangeMap
        (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j).range.toSubmodule
        t.toLinearEquiv) eEta.toLinearEquiv (E))
    (CyclicComplexComparisonInjectiveR23.range_comparisonMap_injective
      (RationalHeckeCornerR2.rationalImage n eA (RK) (alphaK) i j).range.toSubmodule
      t.toLinearEquiv eEta.toLinearEquiv (E))
    (CarterReturnComparisonRangeR23.comparisonMap_range
      C hstruct hroot hlevi F J hJ u hu (linearCharacterRepresentation lam)
      (linearCharacterRepresentation_irreducible lam) Xi hext hB r horder hweyl W data
      n eA i j t.toLinearEquiv eEta.toLinearEquiv)
    Reta inclusion hq g

end Feit.CarterReturnComparisonNormalR23
