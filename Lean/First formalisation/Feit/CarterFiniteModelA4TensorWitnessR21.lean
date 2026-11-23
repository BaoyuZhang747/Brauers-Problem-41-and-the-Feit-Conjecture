import Feit.CarterFiniteModelA4TensorActionR19
import Feit.RationalA4TensorWitnessR21

/-! Record the tensor action on the SAME supplied finite-model family.
The fixed-data theorem supplies every record field; the scale anchor is an
intermediate interface, discharged by the separate original principal caller. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterFiniteModelA4TensorWitnessR21
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterGammaCanonicalReflectionR17
open CyclicLiftFiniteCyclotomicModelR16 ParabolicLeviProjectionR13
open Representation HeckeA4PairDecompositionR19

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
    Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))
  [hN : ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u))).Normal]
  (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  (W : CarterExtremeFamilyReturnR18.FamilyReturn
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "Mdl" => model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "Kc" => FiniteCyclotomicRealisation.field (Mdl)
local notation "rhoK" => lower F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "CPK" => CarterOriginalCoefficientPeriodR16.space C (hg) J hJ (rhoK)
local notation "CPC" => standardInducedSpace C (standardGeometry C (hg)) J hJ rho
local notation "RK" => CarterOriginalCoefficientActionR16.induced C (hg) J hJ (rhoK)
local notation "U" => CarterFiniteModelGeneratorConjugacyR18.generatorUnit
  C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl W.extension
local notation "Ray" => CarterOriginalExtremeFamilyR18.EligibleRay
  C hstruct hroot hlevi J rho

variable {ι : Type*} (hproduct : ReducedWordProduct C) (rayIndex : ι → (CarterOriginalExtremeFamilyR18.EligibleRay C hstruct hroot hlevi J rho))
  (A : ι → Representation.IntertwiningMap
    (Representation.coind (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp rho
        (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ))))
    (Representation.coind (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp rho
        (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ)))))
  (hA : ∀ i, A i ∈ CarterCoefficientSupportSpaceR16.supportSpace
    (C.parabolic b J)
    (MonoidHom.comp rho
      (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ)))
    (C.representative (chosenWeyl C hstruct.2.2.2.2.1 (hroot hstruct)
      (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho
      (rayIndex i).val (rayIndex i).property.1)))
  (parameter : ι → ℚ) (hp : ∀ i, 1 < parameter i)
  (hquad : ∀ i, (A i).toLinearMap * (A i).toLinearMap =
    ((parameter i : ℂ) - 1) • (A i).toLinearMap + (parameter i : ℂ) • 1)
  (Q : (Module.End ℂ (standardInducedSpace C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho))ˣ)
  (hQ : Q.val = CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
    (hroot hstruct) (original_geometry C hstruct hroot hlevi)
    F J hJ u hu rho Xi hext W.extension.z)
  (tau : Equiv.Perm ι)
  (hact : ∀ i, Q.val.comp ((A i).toLinearMap.comp Q.inv) = (A (tau i)).toLinearMap)
  (mat : CoxeterMatrix ι)
  (hmat : ∀ i j, mat (tau i) (tau j) = mat i j)
  (hparam : ∀ i, parameter (tau i) = parameter i)

local notation "qK" => fun i : ι => (parameter i : Kc)
local notation "H" => CoxeterHeckePresentationR2.Algebra Kc mat (qK)
local notation "delta" => HeckeDiagramAutomorphismR18.automorphism Kc mat (qK)
  tau hmat (fun i => congrArg (fun a : ℚ => (a : Kc)) (hparam i))

variable (Psi : (CoxeterHeckePresentationR2.Algebra (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) mat (fun i : ι => (parameter i : FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)))) ≃ₐ[(FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB))] Representation.IntertwiningMap ((CarterOriginalCoefficientActionR16.induced C (original_geometry C hstruct hroot hlevi) J hJ (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB))) ((CarterOriginalCoefficientActionR16.induced C (original_geometry C hstruct hroot hlevi) J hJ (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB))))
  (hPsi : ∀ i, (Psi (CoxeterHeckePresentationR2.generator (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) mat ((fun i : ι => (parameter i : FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)))) i)).toLinearMap =
    (W.normalizations.data (rayIndex i)).2.2.2)


include hproduct hA hp hquad hQ hact hPsi hmat hparam in
theorem nonempty_tensor_witness
    (hodd : ∀ i j, ¬Even (mat i j) → parameter i = parameter j)
    (ell : (Fin 4 ⊕ Fin 4) ≃ ι)
    (hleft : ∀ i j : Fin 4,
      mat (ell (Sum.inl i)) (ell (Sum.inl j)) = CoxeterMatrix.A 4 i j)
    (hright : ∀ i j : Fin 4,
      mat (ell (Sum.inr i)) (ell (Sum.inr j)) = CoxeterMatrix.A 4 i j)
    (hcross : ∀ i j : Fin 4, mat (ell (Sum.inl i)) (ell (Sum.inr j)) = 2)
    (htau : ∀ i : Fin 4, tau (ell (Sum.inr i)) = ell (Sum.inl i))
    (htauLeft : ∀ i : Fin 4, tau (ell (Sum.inl i)) = ell (Sum.inr i.rev))
    (s : ℚ) (hanchor : parameter (ell (Sum.inl 0)) = s ^ 2) :
    Nonempty (RationalA4TensorWitnessR21.Witness
      Kc mat parameter (RK) Psi s (U)) := by
  have haction := CarterFiniteModelA4TensorActionR19.exists_tensor_action
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (F := F) (J := J) (hJ := hJ) (u := u) (hu := hu)
    (rho := rho) (hirr := hirr) (Xi := Xi) (hext := hext) (hB := hB)
    (r := r) (horder := horder) (hweyl := hweyl) (W := W)
    (hproduct := hproduct) (rayIndex := rayIndex) (A := A) (hA := hA)
    (parameter := parameter) (hp := hp) (hquad := hquad)
    (Q := Q) (hQ := hQ) (tau := tau) (hact := hact)
    (mat := mat) (hmat := hmat) (hparam := hparam) (Psi := Psi) (hPsi := hPsi)
    (hodd := hodd) (ell := ell) (hleft := hleft) (hright := hright)
    (hcross := hcross) (htau := htau) (htauLeft := htauLeft)
    (s := s) (hanchor := hanchor)
  exact RationalA4TensorWitnessR21.nonempty_of_exists
    Kc mat parameter (RK) Psi s (U) haction

end Feit.CarterFiniteModelA4TensorWitnessR21
