import Feit.CarterFiniteModelExtensionComparisonR18
import Feit.CarterFiniteModelWordComparisonR18
import Feit.HeckeDiagramEquivarianceR18
import Feit.HeckeBlockCorrectionR14

/-! The SAME extension generator conjugates the SAME K normalization family.
The natural comparison supplies its image Q; faithful operator comparison
reflects the original generator equation, then determines the whole Psi action. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterFiniteModelGeneratorConjugacyR18
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterGammaCanonicalReflectionR17
open CyclicLiftFiniteCyclotomicModelR16 ParabolicLeviProjectionR13

private theorem conjugacy_of_map {K L V W : Type*}
    [Field K] [Field L] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module L W]
    (F : Module.End K V →+* Module.End L W) (hF : Function.Injective F)
    (U : (Module.End K V)ˣ) (Q : (Module.End L W)ˣ)
    (A B : Module.End K V) (C D : Module.End L W)
    (hv : F U.val = Q.val) (hi : F U.inv = Q.inv)
    (hA : F A = C) (hB : F B = D)
    (h : Q.val.comp (C.comp Q.inv) = D) :
    U.val.comp (A.comp U.inv) = B := by
  apply hF
  change F (U.val * (A * U.inv)) = F B
  rw [map_mul, map_mul, hv, hi, hA, hB]
  exact h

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
  (ext : CarterFiniteModelReturnWitnessR17.ExtensionWitness
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "Mdl" => model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "Kc" => FiniteCyclotomicRealisation.field (Mdl)
local notation "rhoK" => lower F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "CPK" => CarterOriginalCoefficientPeriodR16.space C (hg) J hJ (rhoK)
local notation "CPC" => standardInducedSpace C (standardGeometry C (hg)) J hJ rho
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "RC" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp rho (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "OM" => CarterFiniteModelWordComparisonR18.operatorMap
  C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ

def generatorUnit : (Module.End Kc CPK)ˣ :=
  ext.E.asGroupHom (CyclicAutomorphismRepresentationR14.generatorElement F.phi)

local notation "U" => generatorUnit C hstruct hroot hlevi F J hJ u hu rho hirr
  Xi hext hB r horder hweyl ext

theorem generatorUnit_map (Q : (Module.End ℂ CPC)ˣ)
    (hQ : Q.val = CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
      (hroot hstruct) (hg) F J hJ u hu rho Xi hext ext.z) :
    Units.map (OM).toMonoidHom (U) = Q := by
  apply Units.ext
  change (CarterFiniteModelGeneratorComparisonR18.comparison
    C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ).conj
      ((ext.E (CyclicAutomorphismRepresentationR14.generatorElement F.phi)).baseChange ℂ) =
    Q.val
  exact CarterFiniteModelExtensionComparisonR18.extension_generator_eq_unit
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl ext Q hQ

variable {ι : Type*} (hproduct : ReducedWordProduct C)
  (ray : ι → X ⧸ C.rootSpan J)
  (hΓ : ∀ i, ray i ∈ relativeGamma C
    (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)
  (t : ι → CarterFiniteModelExtremeDataR18.NormalizationData
    C J F.phi (C.representative u) rho Xi hext hirr hB
    (original_geometry C hstruct hroot hlevi) hJ)
  (ht : ∀ i, CarterFiniteModelExtremeDataR18.Valid
    C J F.phi (C.representative u) rho Xi hext hirr hB hstruct.2.2.2.2.1
    (hroot hstruct) (original_geometry C hstruct hroot hlevi) (allBaseChoices C)
    hJ (ray i) (hΓ i) (t i))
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
      (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho (ray i) (hΓ i))))
  (parameter : ι → ℚ) (hp : ∀ i, 1 < parameter i)
  (hquad : ∀ i, (A i).toLinearMap * (A i).toLinearMap =
    ((parameter i : ℂ) - 1) • (A i).toLinearMap + (parameter i : ℂ) • 1)

include hproduct ht hA hp hquad in
theorem generator_conjugacy (Q : (Module.End ℂ CPC)ˣ)
    (hQ : Q.val = CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
      (hroot hstruct) (hg) F J hJ u hu rho Xi hext ext.z)
    (tau : Equiv.Perm ι)
    (hact : ∀ i, Q.val.comp ((A i).toLinearMap.comp Q.inv) = (A (tau i)).toLinearMap)
    (i : ι) :
    (U).val.comp ((t i).2.2.2.comp (U).inv) = (t (tau i)).2.2.2 := by
  have hU := generatorUnit_map C hstruct hroot hlevi F J hJ u hu rho hirr
    Xi hext hB r horder hweyl ext Q hQ
  have hval : (OM) (U).val = Q.val := congrArg Units.val hU
  have hinv : (OM) (U).inv = Q.inv := congrArg (fun q : (Module.End ℂ CPC)ˣ => q.inv) hU
  have hgen (j : ι) : (OM) (t j).2.2.2 = (A j).toLinearMap :=
    (CarterFiniteModelGeneratorComparisonR18.valid_matches
      C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ
      hstruct.2.2.2.2.1 (hroot hstruct) (allBaseChoices C) hproduct pin
      (ray j) (hΓ j) (t j) (ht j) (A j) (hA j) (parameter j) (hp j) (hquad j)).1
  exact conjugacy_of_map (K := Kc) (L := ℂ) (V := CPK) (W := CPC)
    (OM) (CarterFiniteModelWordComparisonR18.operatorMap_injective
      C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ)
    (U) Q (t i).2.2.2 (t (tau i)).2.2.2 (A i).toLinearMap (A (tau i)).toLinearMap
    hval hinv (hgen i) (hgen (tau i)) (hact i)

include hproduct ht hA hp hquad in
theorem psi_equivariant (Q : (Module.End ℂ CPC)ˣ)
    (hQ : Q.val = CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
      (hroot hstruct) (hg) F J hJ u hu rho Xi hext ext.z)
    (tau : Equiv.Perm ι)
    (hact : ∀ i, Q.val.comp ((A i).toLinearMap.comp Q.inv) = (A (tau i)).toLinearMap)
    (mat : CoxeterMatrix ι) (q : ι → Kc)
    (hmat : ∀ i j, mat (tau i) (tau j) = mat i j)
    (hq : ∀ i, q (tau i) = q i)
    (Psi : CoxeterHeckePresentationR2.Algebra Kc mat q ≃ₐ[Kc]
      Representation.IntertwiningMap (RK) (RK))
    (hPsi : ∀ i, (Psi (CoxeterHeckePresentationR2.generator Kc mat q i)).toLinearMap =
      (t i).2.2.2) (x : CoxeterHeckePresentationR2.Algebra Kc mat q) :
    (U).val.comp ((Psi x).toLinearMap.comp (U).inv) =
      (Psi (HeckeDiagramAutomorphismR18.automorphism Kc mat q tau hmat hq x)).toLinearMap := by
  letI : SMulCommClass Kc Kc CPK := smulCommClass_self Kc CPK
  letI : Algebra Kc (Module.End Kc CPK) := Module.End.instAlgebra Kc Kc CPK
  let E : CoxeterHeckePresentationR2.Algebra Kc mat q →ₐ[Kc] Module.End Kc CPK :=
    HeckeBlockCorrectionR14.actionMap (RK) Psi.toAlgHom
  apply HeckeDiagramEquivarianceR18.evaluator_equivariant Kc mat q tau hmat hq E (U) ?_ x
  intro i
  change (U).val.comp
      ((Psi (CoxeterHeckePresentationR2.generator Kc mat q i)).toLinearMap.comp (U).inv) =
    (Psi (CoxeterHeckePresentationR2.generator Kc mat q (tau i))).toLinearMap
  have hs := generator_conjugacy C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl ext hproduct ray hΓ t ht A hA parameter hp hquad Q hQ tau hact i
  have hl := congrArg
    (fun T : Module.End Kc CPK => (U).val.comp (T.comp (U).inv)) (hPsi i)
  exact hl.trans (hs.trans (hPsi (tau i)).symm)

end Feit.CarterFiniteModelGeneratorConjugacyR18
