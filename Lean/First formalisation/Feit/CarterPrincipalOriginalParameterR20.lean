import Feit.CarterPrincipalExtremeModelParameterR19
import Feit.CarterExtremeFamilyReturnR18

/-! Attach the principal parameter to the normalization and original
generator already selected by the original coefficient realization.
The supplied W, family, operators and parameters are never reselected.
The actual finite SL2 model at the derived target remains conditional. -/
noncomputable section
open scoped Classical MatrixGroups
namespace Feit.CarterPrincipalOriginalParameterR20
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterGammaCanonicalReflectionR17
open SL2BruhatCoordinatesR19

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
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
  (F : FieldAction C pin) (u : D.W) (hu : C.imageSimple u ∅ = ∅)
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

include hproduct htwo hunramified hequal hG1 hG2 hlam in
theorem exists_target_parameter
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
    ∃ w : D.W, ∃ i : b.support,
      w * chosenWeyl C (hBN) (hroot hstruct) (hg) (allBaseChoices C) ∅
        (rho) a (hTall a a.property) * w⁻¹ =
          standardWall C (standardLongest C (allBaseChoices C)) ∅ i.val ∧
      ∀ φ : Matrix.SpecialLinearGroup (Fin 2) k →* G,
      (φ.comp upperHom).range = C.rootGroup i.val →
      (φ.comp lowerHom).range = C.rootGroup (P.reflectionPerm i.val i.val) →
      φ weyl ∈ D.N →
      (W.normalizations.data ⟨a.val, hTall a a.property, hrays a a.property⟩).2.2.1 =
        (Fintype.card k : ℚ) ∧ param a = (Fintype.card k : ℚ) := by
  have hfixed := original_fixed_facts C hstruct htwo hunramified hequal (hg)
  obtain ⟨htwo', hunramified', hequal'⟩ := hfixed
  have hp := CarterPrincipalExtremeModelParameterR19.exists_target_parameters
    C (hBN) (hroot hstruct) (hg) (allBaseChoices C)
    htwo' hunramified' hequal' pin (hproduct hstruct) hstruct.2.2.2.2.2.2
    (hG1 hstruct) (hG2 hstruct) lam hlam F.phi (C.representative u) Xi hext hB
    a.val (hTall a a.property) (hrays a a.property) W.extension.z W.extension.z_square
  obtain ⟨w, i, hwall, hparameter⟩ := hp
  refine ⟨w, i, hwall, ?_⟩
  intro φ hupper hlower hweylN
  exact hparameter φ hupper hlower hweylN
    (W.normalizations.data ⟨a.val, hTall a a.property, hrays a a.property⟩)
    (W.normalizations.valid ⟨a.val, hTall a a.property, hrays a a.property⟩)
    (A a) (hA a).1 (param a) (hA a).2.2.1 (hA a).2.2.2.1

end Feit.CarterPrincipalOriginalParameterR20
