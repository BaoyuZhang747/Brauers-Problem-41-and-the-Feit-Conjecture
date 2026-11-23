import Feit.CarterPrincipalFrobeniusRealizationFamilyR22
import Feit.CarterReturnRealizationExistenceR23

/-! The original split Frobenius data constructs ONE simultaneous return W
and ONE retained realization record D on that W. Both realizations and their
full scalar-extension square remain available before every compatible A4
labeling. One tensor/eA/j0 then precedes all constituents. Lower normality and
square field cardinality are derived; positive preservation, whole ramification
and the actual labeling laws remain explicit. No replacement W or second
realization-family extraction is made. -/
noncomputable section
open scoped Classical TensorProduct
namespace Feit.CarterPrincipalFrobeniusRetainedExistenceR22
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

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "rho" => linearCharacterRepresentation lam
local notation "X₀" => MonoidHom.comp (rho)
  (LeviSplit.projection (LeviGeometry.full (hg) b ∅ (Finset.empty_subset _)))
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b ∅)) (X₀)

local notation "Mdl" => model F.phi (C.levi ∅) (C.representative u)
  (rho) Xi hext (linearCharacterRepresentation_irreducible lam) hB
local notation "Kc" => FiniteCyclotomicRealisation.field (Mdl)
local notation "rhoK" => lower F.phi (C.levi ∅) (C.representative u)
  (rho) Xi hext (linearCharacterRepresentation_irreducible lam) hB
local notation "RK" => CarterOriginalCoefficientActionR16.induced
  C (hg) ∅ (Finset.empty_subset _) (rhoK)


variable
    (hpositive : Set.MapsTo (relativeEquiv C ∅ u hu)
      (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi)
        (allBaseChoices C) ∅ (linearCharacterRepresentation lam))
      (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi)
        (allBaseChoices C) ∅ (linearCharacterRepresentation lam)))
    (hwhole : ∀ w : D.W, pairStabilizes C ∅ (linearCharacterRepresentation lam) w ↔
      w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup C
        (And.left (And.right (And.right (And.right (And.right hstruct)))))
        (hroot hstruct) (original_geometry C hstruct hroot hlevi)
        (allBaseChoices C) ∅ (linearCharacterRepresentation lam))

include hSimple hproduct htwo hunramified hequal hG1 hG2 hlam hpfield hfourField
  hpositive hwhole in
theorem exists_retained_constituent_family
    (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
    (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0}) :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi ∅) (C.representative u)
      (F.levi_map ∅) (CarterSourceFieldCharacterR15.representative_normalizes
        C (hBN) (hroot hstruct) ∅ u hu)
    ∃ W : CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F ∅ (Finset.empty_subset _) u hu (rho)
      (linearCharacterRepresentation_irreducible lam) Xi hext hB f
      (CarterSimpleFrobeniusOrderR21.orderOf_phi_eq_degree C (hBN)
        (hroot hstruct) (hproduct hstruct) pin F aRoot hFrob hcard) hweyl,
    ∃ data : CarterReturnRealizationDataR22.Data
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (F := F) (J := ∅) (hJ := Finset.empty_subset _) (u := u) (hu := hu)
      («rho» := linearCharacterRepresentation lam)
      (hirr := linearCharacterRepresentation_irreducible lam)
      (Xi := Xi) (hext := hext) (hB := hB) (r := f)
      (horder := CarterSimpleFrobeniusOrderR21.orderOf_phi_eq_degree C
        (And.left (And.right (And.right (And.right (And.right hstruct)))))
        (hroot hstruct) (hproduct hstruct) pin F aRoot hFrob hcard)
      (hweyl := hweyl) (W := W),
    let U := CarterFiniteModelGeneratorConjugacyR18.generatorUnit
      C hstruct hroot hlevi F ∅ (Finset.empty_subset _) u hu (rho)
      (linearCharacterRepresentation_irreducible lam) Xi hext hB f
      (CarterSimpleFrobeniusOrderR21.orderOf_phi_eq_degree C (hBN)
        (hroot hstruct) (hproduct hstruct) pin F aRoot hFrob hcard) hweyl W.extension
    let mat := matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C)
      ∅ (rho) (Sigma.fst data.core.shape)
      (Subtype.val (Sigma.fst (Sigma.snd data.core.shape)))
      (Subtype.property (Sigma.fst (Sigma.snd data.core.shape)))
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
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi ∅) (C.representative u)
      (F.levi_map ∅) (CarterSourceFieldCharacterR15.representative_normalizes
        C (hBN) (hroot hstruct) ∅ u hu)
  have hsquare : IsSquare (Fintype.card k) := by
    rw [hcard]
    exact (even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hfourField)).isSquare_pow p
  have hcusp : Cuspidal C ∅ (rho) := by
    intro J hJ
    exact (Finset.not_ssubset_empty J hJ).elim
  obtain ⟨⟨W, data⟩⟩ := CarterReturnRealizationExistenceR23.nonempty_return_data
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified)
    (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (J := ∅) (hJ := Finset.empty_subset _) (u := u) (hu := hu)
    («rho» := linearCharacterRepresentation lam)
    (hirr := linearCharacterRepresentation_irreducible lam) (hcusp := hcusp)
    (Xi := Xi) (hext := hext) (hB := hB)
    (hpositive := hpositive) (hwhole := hwhole) (r := f)
    (horder := CarterSimpleFrobeniusOrderR21.orderOf_phi_eq_degree C (hBN)
      (hroot hstruct) (hproduct hstruct) pin F aRoot hFrob hcard)
    (hweyl := hweyl) (hsquare := hsquare)
  refine ⟨W, data, ?_⟩
  exact CarterPrincipalFrobeniusRealizationFamilyR22.exists_constituent_family
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified)
    (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (hpfield := hpfield) (aRoot := aRoot) (f := f)
    (hFrob := hFrob) (hcard := hcard) (hfourField := hfourField)
    (u := u) (hu := hu) (lam := lam) (hlam := hlam)
    (Xi := Xi) (hext := hext) (hB := hB) (hweyl := hweyl)
    (W := W) (data := data) hBasis hAbsolute

end Feit.CarterPrincipalFrobeniusRetainedExistenceR22
