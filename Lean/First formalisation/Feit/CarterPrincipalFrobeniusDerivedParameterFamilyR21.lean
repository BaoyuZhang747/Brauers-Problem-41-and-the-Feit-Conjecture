import Feit.CarterPrincipalFrobeniusConstituentFamilyR21
import Feit.CarterPrincipalOriginalFieldParameterR21
import Feit.CarterSimpleFrobeniusOrderR21

/-! For the SAME supplied original return family and operators, every
principal parameter equals the original field size. This derives both
parameter invariance under the supplied ray permutation and equality across
odd braid edges before applying the fixed constituent-family theorem once.
The designated split Frobenius hypotheses, matrix and geometric action data
remain explicit; no family, operator or coefficient model is reselected. -/
noncomputable section
open scoped Classical TensorProduct
namespace Feit.CarterPrincipalFrobeniusDerivedParameterFamilyR21
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterGammaCanonicalReflectionR17
open CyclicLiftFiniteCyclotomicModelR16
open ParabolicLeviProjectionR13

universe uG

variable {G : Type uG} {I X Y : Type*} [Group G] [Fintype G] [Fintype I]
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
  (aRoot : I) (f : ℕ) (hFrob : ∀ t : k, F.sigma t = t ^ p)
  (hcard : Fintype.card k = p ^ f) (hfourField : 4 ∣ f)
  (u : D.W) (hu : C.imageSimple u ∅ = ∅)
  (lam : C.levi ∅ →* ℂˣ) (hlam : orderOf lam = 5)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi ∅) (C.representative u)) (Fin 1 → ℂ))
  (hext : ∀ l : C.levi ∅,
    Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi ∅)
      (C.representative u) l) = linearCharacterRepresentation lam l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi ∅) (C.representative u)))
  (hweyl : u ^ f = 1)
  [hN : ((CyclicLiftGeometryR14.lower F.phi (C.levi ∅)).subgroupOf
    (CyclicLiftQuotientR14.carrier F.phi (C.levi ∅) (C.representative u))).Normal]

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "rho" => linearCharacterRepresentation lam
local notation "X₀" => MonoidHom.comp (rho)
  (LeviSplit.projection (LeviGeometry.full (hg) b ∅ (Finset.empty_subset _)))
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b ∅)) (X₀)

variable
    (W : CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F ∅ (Finset.empty_subset _) u hu (linearCharacterRepresentation lam)
      (linearCharacterRepresentation_irreducible lam) Xi hext hB f
      (CarterSimpleFrobeniusOrderR21.orderOf_phi_eq_degree C
        (And.left (And.right (And.right (And.right (And.right hstruct)))))
        (hroot hstruct) (hproduct hstruct) pin F aRoot hFrob hcard) hweyl)

local notation "Mdl" => model F.phi (C.levi ∅) (C.representative u)
  (rho) Xi hext (linearCharacterRepresentation_irreducible lam) hB
local notation "Kc" => FiniteCyclotomicRealisation.field (Mdl)
local notation "rhoK" => lower F.phi (C.levi ∅) (C.representative u)
  (rho) Xi hext (linearCharacterRepresentation_irreducible lam) hB
local notation "RK" => CarterOriginalCoefficientActionR16.induced
  C (hg) ∅ (Finset.empty_subset _) (rhoK)
local notation "U" => CarterFiniteModelGeneratorConjugacyR18.generatorUnit
  C hstruct hroot hlevi F ∅ (Finset.empty_subset _) u hu (rho)
  (linearCharacterRepresentation_irreducible lam) Xi hext hB f
  (CarterSimpleFrobeniusOrderR21.orderOf_phi_eq_degree C (hBN)
    (hroot hstruct) (hproduct hstruct) pin F aRoot hFrob hcard) hweyl W.extension

variable
    (T : Finset (X ⧸ C.rootSpan ∅))
    (hTall : ∀ q ∈ T, q ∈ relativeGamma C ((original_geometry C hstruct hroot hlevi)) (allBaseChoices C) ∅ ((linearCharacterRepresentation lam)))
    (hrays : ∀ q ∈ T, PositiveExtremeRayR17.ExtremePositiveRay
      (positiveRelativeGamma C ((original_geometry C hstruct hroot hlevi)) (allBaseChoices C) ∅ ((linearCharacterRepresentation lam))) q)
    (A : T → Representation.IntertwiningMap
      (Representation.coind (Subgroup.subtype (C.parabolic b ∅))
        (MonoidHom.comp (linearCharacterRepresentation lam)
          (LeviSplit.projection (LeviGeometry.full
            (original_geometry C hstruct hroot hlevi) b ∅ (Finset.empty_subset _)))))
      (Representation.coind (Subgroup.subtype (C.parabolic b ∅))
        (MonoidHom.comp (linearCharacterRepresentation lam)
          (LeviSplit.projection (LeviGeometry.full
            (original_geometry C hstruct hroot hlevi) b ∅ (Finset.empty_subset _))))))
    (param : T → ℚ)
    (hA : ∀ a : T,
      A a ∈ CarterCoefficientSupportSpaceR16.supportSpace (C.parabolic b ∅)
        (MonoidHom.comp (linearCharacterRepresentation lam)
          (LeviSplit.projection (LeviGeometry.full
            (original_geometry C hstruct hroot hlevi) b ∅ (Finset.empty_subset _))))
        (C.representative (chosenWeyl C
          (And.left (And.right (And.right (And.right (And.right hstruct)))))
          (hroot hstruct) (original_geometry C hstruct hroot hlevi)
          (allBaseChoices C) ∅ (linearCharacterRepresentation lam)
          a (hTall a a.property))) ∧
      A a ≠ 0 ∧ 1 < param a ∧
      (A a).toLinearMap * (A a).toLinearMap =
        ((param a : ℂ) - 1) • (A a).toLinearMap + (param a : ℂ) • 1 ∧
      LinearIndependent ℂ ![(A a).toLinearMap, 1])
    (Q : (Module.End ℂ
      (standardInducedSpace C (standardGeometry C ((original_geometry C hstruct hroot hlevi))) ∅ (Finset.empty_subset _) ((linearCharacterRepresentation lam))))ˣ)
    (hQ : Q.val = CarterOriginalCorrectedPeriodR16.corrected
      C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) (hroot hstruct) ((original_geometry C hstruct hroot hlevi)) F ∅ (Finset.empty_subset _) u hu ((linearCharacterRepresentation lam)) Xi hext
      W.extension.z)
    (tau : Equiv.Perm T)
    (hact : ∀ a, Q.val.comp ((A a).toLinearMap.comp Q.inv) = (A (tau a)).toLinearMap)
    (mat : CoxeterMatrix T)
    (hmat : ∀ a b, mat (tau a) (tau b) = mat a b)
    (Psi : CoxeterHeckePresentationR2.Algebra (FiniteCyclotomicRealisation.field ((model F.phi (C.levi ∅) (C.representative u)
  ((linearCharacterRepresentation lam)) Xi hext (linearCharacterRepresentation_irreducible lam) hB))) mat (fun a : T => (param a : (FiniteCyclotomicRealisation.field ((model F.phi (C.levi ∅) (C.representative u)
  ((linearCharacterRepresentation lam)) Xi hext (linearCharacterRepresentation_irreducible lam) hB)))))
      ≃ₐ[(FiniteCyclotomicRealisation.field ((model F.phi (C.levi ∅) (C.representative u)
  ((linearCharacterRepresentation lam)) Xi hext (linearCharacterRepresentation_irreducible lam) hB)))] Representation.IntertwiningMap ((CarterOriginalCoefficientActionR16.induced
  C ((original_geometry C hstruct hroot hlevi)) ∅ (Finset.empty_subset _) ((lower F.phi (C.levi ∅) (C.representative u)
  ((linearCharacterRepresentation lam)) Xi hext (linearCharacterRepresentation_irreducible lam) hB)))) ((CarterOriginalCoefficientActionR16.induced
  C ((original_geometry C hstruct hroot hlevi)) ∅ (Finset.empty_subset _) ((lower F.phi (C.levi ∅) (C.representative u)
  ((linearCharacterRepresentation lam)) Xi hext (linearCharacterRepresentation_irreducible lam) hB)))))
    (hPsi : ∀ a : T,
      (Psi (CoxeterHeckePresentationR2.generator (FiniteCyclotomicRealisation.field ((model F.phi (C.levi ∅) (C.representative u)
  ((linearCharacterRepresentation lam)) Xi hext (linearCharacterRepresentation_irreducible lam) hB))) mat (fun a : T => (param a : (FiniteCyclotomicRealisation.field ((model F.phi (C.levi ∅) (C.representative u)
  ((linearCharacterRepresentation lam)) Xi hext (linearCharacterRepresentation_irreducible lam) hB)))))
        a)).toLinearMap =
          (W.normalizations.data ⟨a.val, hTall a a.property, hrays a a.property⟩).2.2.2)
    (ell : (Fin 4 ⊕ Fin 4) ≃ T)
    (hleft : ∀ i j : Fin 4,
      mat (ell (Sum.inl i)) (ell (Sum.inl j)) = CoxeterMatrix.A 4 i j)
    (hright : ∀ i j : Fin 4,
      mat (ell (Sum.inr i)) (ell (Sum.inr j)) = CoxeterMatrix.A 4 i j)
    (hcross : ∀ i j : Fin 4, mat (ell (Sum.inl i)) (ell (Sum.inr j)) = 2)
    (htau : ∀ i : Fin 4, tau (ell (Sum.inr i)) = ell (Sum.inl i))
    (htauLeft : ∀ i : Fin 4, tau (ell (Sum.inl i)) = ell (Sum.inr i.rev))

include hSimple hproduct htwo hunramified hequal hG1 hG2 hlam hpfield hfourField
  hA hQ hact hmat hPsi hleft hright hcross htau htauLeft in
theorem exists_constituent_family
    (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
    (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0}) :
    ∃ tensor : RationalA4TensorWitnessR21.Witness
      Kc mat param (RK) Psi W.extension.z (U),
    ∃ (m : ℕ) (d₀ : Fin m → ℕ), (∀ i, NeZero (d₀ i)) ∧
      ∃ eA : CoxeterHeckePresentationR2.TypeA ℚ 5 (W.extension.z ^ 2) ≃ₐ[ℚ]
        ∀ i, Matrix (Fin (d₀ i)) (Fin (d₀ i)) ℚ,
      ∃ j0 : ∀ i : Fin m × Fin m, Fin (d₀ i.1) × Fin (d₀ i.2),
      ∀ (η : Irr G) (fη : Representation.IntertwiningMap η.realization.representation (R)),
        fη ≠ 0 → (∀ g : G, η (F.phi g) = η g) →
        Nonempty (CarterConstituentWitnessR21.ConstituentWitness
          C hstruct hroot hlevi F ∅ (Finset.empty_subset _) u hu (rho)
          (linearCharacterRepresentation_irreducible lam) Xi hext hB f
          (CarterSimpleFrobeniusOrderR21.orderOf_phi_eq_degree C (hBN)
            (hroot hstruct) (hproduct hstruct) pin F aRoot hFrob hcard)
          hweyl W (fun i => Fin (d₀ i)) mat param Psi W.extension.z
          tensor.decomposition eA j0 η) := by
  have horder := CarterSimpleFrobeniusOrderR21.orderOf_phi_eq_degree
    C (hBN) (hroot hstruct) (hproduct hstruct) pin F aRoot hFrob hcard
  have hfour : 4 ∣ orderOf F.phi := horder.symm ▸ hfourField
  have hconstant : ∀ a : T, param a = (Fintype.card k : ℚ) := by
    intro a
    have hparameter := CarterPrincipalOriginalFieldParameterR21.parameters_eq_card
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F hpfield hfour u hu lam hlam Xi hext hB f horder hweyl
      W T hTall hrays A param hA a
    exact hparameter.2
  have hparam : ∀ a, param (tau a) = param a :=
    fun a => (hconstant (tau a)).trans (hconstant a).symm
  have hodd : ∀ a b, ¬Even (mat a b) → param a = param b :=
    fun a b _ => (hconstant a).trans (hconstant b).symm
  exact CarterPrincipalFrobeniusConstituentFamilyR21.exists_constituent_family
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified)
    (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (hpfield := hpfield) (aRoot := aRoot) (f := f)
    (hFrob := hFrob) (hcard := hcard) (hfourField := hfourField)
    (u := u) (hu := hu) (lam := lam) (hlam := hlam)
    (Xi := Xi) (hext := hext) (hB := hB) (hweyl := hweyl) (W := W)
    (T := T) (hTall := hTall) (hrays := hrays) (A := A) (param := param) (hA := hA)
    (Q := Q) (hQ := hQ) (tau := tau) (hact := hact)
    (mat := mat) (hmat := hmat) (hparam := hparam) (Psi := Psi) (hPsi := hPsi)
    (hodd := hodd) (ell := ell) (hleft := hleft) (hright := hright)
    (hcross := hcross) (htau := htau) (htauLeft := htauLeft) hBasis hAbsolute

end Feit.CarterPrincipalFrobeniusDerivedParameterFamilyR21
