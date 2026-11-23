import Feit.CarterPrincipalFrobeniusDiagramFamilyR21
import Feit.CarterReturnRealizationFactsR23

/-! A supplied retained realization record gives the original split
constituent family on that SAME W, Q and Psi. Both original realizations and
their scalar-extension square stay in the record. The record precedes every
compatible A4 labeling; one tensor/eA/j0 then precedes all constituents.
This consumer makes no return-family choice or second existence call. -/
noncomputable section
open scoped Classical TensorProduct
namespace Feit.CarterPrincipalFrobeniusRealizationFamilyR22
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterGammaCanonicalReflectionR17
open CyclicLiftFiniteCyclotomicModelR16
open ParabolicLeviProjectionR13
open CarterRelativeActionR14 CarterGammaCoxeterPresentationR17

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
    (data : CarterReturnRealizationDataR22.Data
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (F := F) (J := ∅) (hJ := Finset.empty_subset _) (u := u) (hu := hu)
      («rho» := linearCharacterRepresentation lam)
      (hirr := linearCharacterRepresentation_irreducible lam)
      (Xi := Xi) (hext := hext) (hB := hB) (r := f)
      (horder := CarterSimpleFrobeniusOrderR21.orderOf_phi_eq_degree C
        (And.left (And.right (And.right (And.right (And.right hstruct)))))
        (hroot hstruct) (hproduct hstruct) pin F aRoot hFrob hcard)
      (hweyl := hweyl) (W := W))

local notation "mat" => matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C)
  ∅ (rho) (Sigma.fst data.core.shape)
  (Subtype.val (Sigma.fst (Sigma.snd data.core.shape)))
  (Subtype.property (Sigma.fst (Sigma.snd data.core.shape)))

include hSimple hproduct htwo hunramified hequal hG1 hG2 hlam hpfield hfourField in
theorem exists_constituent_family
    (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
    (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0}) :
    ∀ (ell : (Fin 4 ⊕ Fin 4) ≃ data.core.shape.1),
      (∀ i j : Fin 4, mat (ell (Sum.inl i)) (ell (Sum.inl j)) = CoxeterMatrix.A 4 i j) →
      (∀ i j : Fin 4, mat (ell (Sum.inr i)) (ell (Sum.inr j)) = CoxeterMatrix.A 4 i j) →
      (∀ i j : Fin 4, mat (ell (Sum.inl i)) (ell (Sum.inr j)) = 2) →
      (∀ i : Fin 4, data.core.tau (ell (Sum.inr i)) = ell (Sum.inl i)) →
      (∀ i : Fin 4, data.core.tau (ell (Sum.inl i)) = ell (Sum.inr i.rev)) →
    ∃ tensor : RationalA4TensorWitnessR21.Witness
      Kc mat data.core.param (RK) data.realizations.Psi W.extension.z (U),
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
          hweyl W (fun i => Fin (d₀ i)) mat data.core.param data.realizations.Psi W.extension.z
          tensor.decomposition eA j0 η) := by
  intro ell hleft hright hcross htau htauLeft
  have facts := CarterReturnRealizationFactsR23.tensorFacts
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (F := F) (J := ∅) (hJ := Finset.empty_subset _) (u := u) (hu := hu)
    («rho» := linearCharacterRepresentation lam)
    (hirr := linearCharacterRepresentation_irreducible lam)
    (Xi := Xi) (hext := hext) (hB := hB) (r := f)
    (horder := CarterSimpleFrobeniusOrderR21.orderOf_phi_eq_degree C (hBN)
      (hroot hstruct) (hproduct hstruct) pin F aRoot hFrob hcard)
    (hweyl := hweyl) (W := W) (data := data)
  have hfamily := CarterPrincipalFrobeniusDiagramFamilyR21.exists_constituent_family
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified)
    (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (hpfield := hpfield) (aRoot := aRoot) (f := f)
    (hFrob := hFrob) (hcard := hcard) (hfourField := hfourField)
    (u := u) (hu := hu) (lam := lam) (hlam := hlam)
    (Xi := Xi) (hext := hext) (hB := hB) (hweyl := hweyl) (W := W)
    (T := data.core.shape.1) (hTall := data.core.shape.2.1.val) (hrays := facts.rays)
    (A := data.core.A) (param := data.core.param) (hA := facts.supported)
    (Q := data.core.Q) (hQ := facts.corrected) (tau := data.core.tau)
    (hact := facts.action)
    («mat» := (mat)) (Psi := data.realizations.Psi) (hPsi := facts.generator)
    (ell := ell) (hleft := hleft) (hright := hright)
    (hcross := hcross) (htau := htau) (htauLeft := htauLeft) hBasis hAbsolute
  exact hfamily

end Feit.CarterPrincipalFrobeniusRealizationFamilyR22
