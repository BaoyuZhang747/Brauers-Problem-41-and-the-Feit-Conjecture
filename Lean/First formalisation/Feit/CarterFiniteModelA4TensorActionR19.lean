import Feit.CarterFiniteModelLocalPrimitiveExtensionR19
import Feit.HeckeA4PairRationalActionR19

/-! The SAME original return family and coefficient realization construct the
rational two-A4 tensor dictionary and its whole generator action. Only the
concrete label/block/permutation laws and one square-parameter anchor remain;
no rational type equivalence, global tensor-action or E8 labeling is supplied. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterFiniteModelA4TensorActionR19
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
theorem exists_tensor_action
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
    ∃ hs : s ≠ 0,
    ∃ eH : CoxeterHeckePresentationR2.Algebra ℚ mat parameter ≃ₐ[ℚ]
        (CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ⊗[ℚ]
          CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2)),
      (∀ i, parameter i = s ^ 2) ∧
      let alphaH := HeckeRationalActionRecognitionR18.rationalEquiv
        Kc mat parameter (RK) Psi
      let alphaT :=
        (Algebra.TensorProduct.congr (AlgEquiv.refl : Kc ≃ₐ[Kc] Kc) eH.symm).trans alphaH
      ∀ a b : CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2),
        (U).val.comp ((SourceHeckeCornerR2.image (RK) alphaT
          (a ⊗ₜ[ℚ] b)).toLinearMap.comp (U).inv) =
        (SourceHeckeCornerR2.image (RK) alphaT
          (b ⊗ₜ[ℚ] ((TypeA4LongestWordUnitR13.deltaUnit (s ^ 2) (pow_ne_zero 2 hs)).val *
            a * (TypeA4LongestWordUnitR13.deltaUnit (s ^ 2) (pow_ne_zero 2 hs)).inv))).toLinearMap := by
  have hsq : 1 < s ^ 2 := hanchor ▸ hp (ell (Sum.inl 0))
  have hs : s ≠ 0 := by
    intro hz
    rw [hz] at hsq
    norm_num at hsq
  let eH := decomposition mat parameter ell hleft hright hcross hodd
    tau htau hparam (s ^ 2) hanchor
  refine ⟨hs, eH, ?_, ?_⟩
  · exact constant_parameter mat parameter ell hleft hodd
      tau htau hparam (s ^ 2) hanchor
  dsimp only
  intro a b
  exact HeckeA4PairRationalActionR19.tensor_action Kc mat parameter tau hmat hparam
    (RK) Psi (U)
    (fun x => CarterFiniteModelLocalPrimitiveExtensionR19.hecke_conjugacy
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl W
      hproduct rayIndex A hA parameter hp hquad Q hQ tau hact mat hmat hparam Psi hPsi x)
    ell hleft hright hcross hodd htau htauLeft (s ^ 2) (pow_ne_zero 2 hs) hanchor a b

end Feit.CarterFiniteModelA4TensorActionR19
