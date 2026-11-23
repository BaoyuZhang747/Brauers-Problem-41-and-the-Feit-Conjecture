import Feit.CarterPrincipalA4ParameterR20
import Feit.CarterFiniteModelA4TensorActionR19
import Feit.RationalA4TensorActionR19
import Mathlib.Tactic.Trace

/-! The actual principal tensor action with the parameter anchor derived
from one adapted finite SL2 target. The same supplied W, original generators,
parameter family and coefficient realization are retained throughout. -/
noncomputable section
open scoped Classical MatrixGroups TensorProduct
namespace Feit.CarterPrincipalA4TensorDiagnosticR20
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterGammaCanonicalReflectionR17
open SL2BruhatCoordinatesR19 CyclicLiftFiniteCyclotomicModelR16
open ParabolicLeviProjectionR13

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

variable
    (W : CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F ∅ (Finset.empty_subset _) u hu (linearCharacterRepresentation lam)
      (linearCharacterRepresentation_irreducible lam) Xi hext hB r horder hweyl)

local notation "Mdl" => model F.phi (C.levi ∅) (C.representative u)
  (rho) Xi hext (linearCharacterRepresentation_irreducible lam) hB
local notation "Kc" => FiniteCyclotomicRealisation.field (Mdl)
local notation "rhoK" => lower F.phi (C.levi ∅) (C.representative u)
  (rho) Xi hext (linearCharacterRepresentation_irreducible lam) hB
local notation "RK" => CarterOriginalCoefficientActionR16.induced
  C (hg) ∅ (Finset.empty_subset _) (rhoK)
local notation "U" => CarterFiniteModelGeneratorConjugacyR18.generatorUnit
  C hstruct hroot hlevi F ∅ (Finset.empty_subset _) u hu (rho)
  (linearCharacterRepresentation_irreducible lam) Xi hext hB r horder hweyl W.extension

include hproduct htwo hunramified hequal hG1 hG2 hlam in
theorem exists_target_tensor_action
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
    (Q : (Module.End ℂ
      (standardInducedSpace C (standardGeometry C (hg)) ∅ (Finset.empty_subset _) (rho)))ˣ)
    (hQ : Q.val = CarterOriginalCorrectedPeriodR16.corrected
      C (hBN) (hroot hstruct) (hg) F ∅ (Finset.empty_subset _) u hu (rho) Xi hext
      W.extension.z)
    (tau : Equiv.Perm T)
    (hact : ∀ a, Q.val.comp ((A a).toLinearMap.comp Q.inv) = (A (tau a)).toLinearMap)
    (mat : CoxeterMatrix T)
    (hmat : ∀ a b, mat (tau a) (tau b) = mat a b)
    (hparam : ∀ a, param (tau a) = param a)
    (Psi : CoxeterHeckePresentationR2.Algebra Kc mat (fun a : T => (param a : Kc))
      ≃ₐ[Kc] Representation.IntertwiningMap (RK) (RK))
    (hPsi : ∀ a : T,
      (Psi (CoxeterHeckePresentationR2.generator Kc mat (fun a : T => (param a : Kc))
        a)).toLinearMap =
          (W.normalizations.data ⟨a.val, hTall a a.property, hrays a a.property⟩).2.2.2)
    (hodd : ∀ a b, ¬Even (mat a b) → param a = param b)
    (ell : (Fin 4 ⊕ Fin 4) ≃ T)
    (hleft : ∀ i j : Fin 4,
      mat (ell (Sum.inl i)) (ell (Sum.inl j)) = CoxeterMatrix.A 4 i j)
    (hright : ∀ i j : Fin 4,
      mat (ell (Sum.inr i)) (ell (Sum.inr j)) = CoxeterMatrix.A 4 i j)
    (hcross : ∀ i j : Fin 4, mat (ell (Sum.inl i)) (ell (Sum.inr j)) = 2)
    (htau : ∀ i : Fin 4, tau (ell (Sum.inr i)) = ell (Sum.inl i))
    (htauLeft : ∀ i : Fin 4, tau (ell (Sum.inl i)) = ell (Sum.inr i.rev)) :
    ∃ w : D.W, ∃ i : b.support,
      w * chosenWeyl C (hBN) (hroot hstruct) (hg) (allBaseChoices C) ∅
        (rho) (ell (Sum.inl 0)) (hTall _ (ell (Sum.inl 0)).property) * w⁻¹ =
          standardWall C (standardLongest C (allBaseChoices C)) ∅ i.val ∧
      ∀ φ : Matrix.SpecialLinearGroup (Fin 2) k →* G,
      (φ.comp upperHom).range = C.rootGroup i.val →
      (φ.comp lowerHom).range = C.rootGroup (P.reflectionPerm i.val i.val) →
      φ weyl ∈ D.N →
      ∃ hs : W.extension.z ≠ 0,
      ∃ eH : CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[ℚ]
          (CoxeterHeckePresentationR2.TypeA ℚ 5 (W.extension.z ^ 2) ⊗[ℚ]
            CoxeterHeckePresentationR2.TypeA ℚ 5 (W.extension.z ^ 2)),
        (∀ a, param a = W.extension.z ^ 2) ∧
        let alphaH := HeckeRationalActionRecognitionR18.rationalEquiv
          Kc mat param (RK) Psi
        let alphaT :=
          (Algebra.TensorProduct.congr (AlgEquiv.refl : Kc ≃ₐ[Kc] Kc) eH.symm).trans alphaH
        RationalA4TensorActionR19.Holds W.extension.z hs (RK) alphaT (U) := by
  trace "PRINCIPAL_TENSOR_STAGE_1_PROOF_ENTERED"
  have hp := CarterPrincipalA4ParameterR20.exists_constant_parameter
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F u hu lam hlam Xi hext hB r horder hweyl W T hTall hrays A param hA
    mat ell hleft hodd tau htau hparam
  trace "PRINCIPAL_TENSOR_STAGE_2_PARAMETER_TERM_BUILT"
  obtain ⟨_, _, w, i, hwall, htarget⟩ := hp
  trace "PRINCIPAL_TENSOR_STAGE_3_PARAMETER_DESTRUCTURED"
  refine ⟨w, i, hwall, ?_⟩
  intro φ hupper hlower hweylN
  trace "PRINCIPAL_TENSOR_STAGE_4_BEFORE_ANCHOR"
  have hanchor := (htarget φ hupper hlower hweylN).2 (ell (Sum.inl 0))
  trace "PRINCIPAL_TENSOR_STAGE_5_BEFORE_ACTUAL_ACTION"
  have haction := CarterFiniteModelA4TensorActionR19.exists_tensor_action
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (F := F) (J := ∅) (hJ := Finset.empty_subset _) (u := u) (hu := hu)
    («rho» := (rho)) (hirr := linearCharacterRepresentation_irreducible lam)
    (Xi := Xi) (hext := hext) (hB := hB)
    (r := r) (horder := horder) (hweyl := hweyl) (W := W)
    (hproduct := hproduct hstruct)
    (rayIndex := fun a : T => ⟨a.val, hTall a a.property, hrays a a.property⟩)
    (A := A) (hA := fun a => (hA a).1)
    (parameter := param) (hp := fun a => (hA a).2.2.1)
    (hquad := fun a => (hA a).2.2.2.1)
    (Q := Q) (hQ := hQ) (tau := tau) (hact := hact)
    (mat := mat) (hmat := hmat) (hparam := hparam) (Psi := Psi) (hPsi := hPsi)
    (hodd := hodd) (ell := ell) (hleft := hleft) (hright := hright)
    (hcross := hcross) (htau := htau) (htauLeft := htauLeft)
    (s := W.extension.z) (hanchor := hanchor)
  trace "PRINCIPAL_TENSOR_STAGE_6_ACTUAL_ACTION_BUILT"
  exact haction
  trace "PRINCIPAL_TENSOR_STAGE_7_HOLDS_CLOSED"

end Feit.CarterPrincipalA4TensorDiagnosticR20
