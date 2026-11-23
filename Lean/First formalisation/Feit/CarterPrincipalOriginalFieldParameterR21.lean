import Feit.CarterPrincipalExtremeFieldModelParameterR21
import Feit.CarterExtremeFamilyReturnR18

/-! The original principal realization has parameter card(k) on each
SAME supplied normalization tuple and original generator, using the original
simple-group field action. W, the family and its operators are never
reselected; no finite rank-one map or desired parameter is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPrincipalOriginalFieldParameterR21
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterGammaCanonicalReflectionR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [hSimple : IsSimpleGroup G]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (hpfield : orderOf (p : ZMod 5) = 4)
  (hfour : 4 ∣ orderOf F.phi) (u : D.W) (hu : C.imageSimple u ∅ = ∅)
  (lam : C.levi ∅ →* ℂˣ) (hlam : orderOf lam = 5)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi ∅) (C.representative u)) (Fin 1 → ℂ))
  (hext : ∀ l : C.levi ∅,
    Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi ∅)
      (C.representative u) l) = linearCharacterRepresentation lam l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi ∅) (C.representative u)))
  (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  [hN : ((CyclicLiftGeometryR14.lower F.phi (C.levi ∅)).subgroupOf
    (CyclicLiftQuotientR14.carrier F.phi (C.levi ∅) (C.representative u))).Normal]

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "rho" => linearCharacterRepresentation lam
local notation "X₀" => MonoidHom.comp (rho)
  (LeviSplit.projection (LeviGeometry.full (hg) b ∅ (Finset.empty_subset _)))
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b ∅)) (X₀)

include hSimple hproduct htwo hunramified hequal hG1 hG2 hlam hpfield hfour in
theorem parameters_eq_card
    (W : CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F ∅ (Finset.empty_subset _) u hu (rho)
      (linearCharacterRepresentation_irreducible lam) Xi hext hB r horder hweyl)
    (T : Finset (X ⧸ C.rootSpan ∅))
    (hTall : ∀ q ∈ T, q ∈ relativeGamma C (hg) (allBaseChoices C) ∅ (rho))
    (hrays : ∀ q ∈ T, PositiveExtremeRayR17.ExtremePositiveRay
      (positiveRelativeGamma C (hg) (allBaseChoices C) ∅ (rho)) q)
    (A : T → Representation.IntertwiningMap R R) (param : T → ℚ)
    (hA : ∀ a : T,
      A a ∈ CarterCoefficientSupportSpaceR16.supportSpace (C.parabolic b ∅) (X₀)
        (C.representative (chosenWeyl C (hBN) (hroot hstruct) (hg)
          (allBaseChoices C) ∅ (rho) a (hTall a a.property))) ∧
      A a ≠ 0 ∧ 1 < param a ∧
      (A a).toLinearMap * (A a).toLinearMap =
        ((param a : ℂ) - 1) • (A a).toLinearMap + (param a : ℂ) • 1 ∧
      LinearIndependent ℂ ![(A a).toLinearMap, 1])
    (a : T) :
    (W.normalizations.data ⟨a.val, hTall a a.property, hrays a a.property⟩).2.2.1 =
      (Fintype.card k : ℚ) ∧ param a = (Fintype.card k : ℚ) := by
  have hfixed := original_fixed_facts C hstruct htwo hunramified hequal (hg)
  obtain ⟨htwo', hunramified', hequal'⟩ := hfixed
  have hp := CarterPrincipalExtremeFieldModelParameterR21.exists_target_parameters
    C (hBN) (hroot hstruct) (hg) (allBaseChoices C)
    htwo' hunramified' hequal' pin (hproduct hstruct) hstruct.2.2.2.2.2.2
    (hG1 hstruct) (hG2 hstruct) F hpfield hfour lam hlam F.phi (C.representative u) Xi hext hB
    a.val (hTall a a.property) (hrays a a.property) W.extension.z W.extension.z_square
  obtain ⟨w, i, hwall, hparameter⟩ := hp
  exact hparameter
    (W.normalizations.data ⟨a.val, hTall a a.property, hrays a a.property⟩)
    (W.normalizations.valid ⟨a.val, hTall a a.property, hrays a a.property⟩)
    (A a) (hA a).1 (param a) (hA a).2.2.1 (hA a).2.2.2.1

end Feit.CarterPrincipalOriginalFieldParameterR21
