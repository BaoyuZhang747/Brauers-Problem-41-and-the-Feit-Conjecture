import Feit.MatrixComponentScalarExtensionR19
import Feit.CarterFiniteModelGeneratorConjugacyR18
import Feit.CarterFiniteModelCommutantR18
import Feit.HeckeRationalActionRecognitionR18

/-! The SAME rational full block over K and Complex is related by the
actual whole-Xi model comparison. The original extension generator maps
to the original corrected unit, so commutation reflects faithfully.
The existing full Hecke scalar square identifies the complex block's value. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterFiniteModelBlockReflectionR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CyclicLiftFiniteCyclotomicModelR16
open ParabolicLeviProjectionR13 MatrixComponentScalarExtensionR19
open StandardMatrixProductCornerR2 MatrixComponentRangeR14


private theorem scalar_block_value
    (K : Type*) [Field K] [CharZero K] [Algebra K ℂ]
    {A B : Type*} [Semiring A] [Algebra K A] [Semiring B] [Algebra ℂ B]
    {κ ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (mat : CoxeterMatrix κ) (param : κ → ℚ)
    (eA : CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[ℚ]
      MatrixProduct (K := ℚ) n)
    (Psi : CoxeterHeckePresentationR2.Algebra K mat
      (fun i => algebraMap ℚ K (param i)) ≃ₐ[K] A)
    (cmp : ℂ ⊗[K] A ≃ₐ[ℂ] B)
    (Phi : CoxeterHeckePresentationR2.Algebra ℂ mat
      (fun i => algebraMap K ℂ (algebraMap ℚ K (param i))) ≃ₐ[ℂ] B)
    (hSquare : ∀ z : ℂ ⊗[K] CoxeterHeckePresentationR2.Algebra K mat
        (fun i => algebraMap ℚ K (param i)),
      cmp (Psi.toLinearMap.baseChange ℂ z) =
        Phi (HeckeScalarExtensionR18.scalarExtension K ℂ mat
          (fun i => algebraMap ℚ K (param i)) z)) (i : ι) :
    MatrixComponentScalarExtensionR19.matrixDecomposition K ℂ n
      ((RationalMatrixBaseChangeR2.splitBaseChange K n eA).symm.trans
        ((HeckeScalarExtensionR18.scalarExtension ℚ K mat param).trans Psi))
      cmp (Pi.single i 1) =
      Phi (HeckeScalarExtensionR18.coefficientMap K ℂ mat
        (fun i => algebraMap ℚ K (param i))
        (HeckeScalarExtensionR18.coefficientMap ℚ K mat param
          (eA.symm (Pi.single i 1)))) := by
  let α := (HeckeScalarExtensionR18.scalarExtension ℚ K mat param).trans Psi
  let φ := (RationalMatrixBaseChangeR2.splitBaseChange K n eA).symm.trans α
  let x := eA.symm (Pi.single i 1)
  have hr := MatrixComponentScalarExtensionR19.rational_component
    (K := K) n eA α i
  have hv : α (1 ⊗ₜ[ℚ] x) =
      Psi (HeckeScalarExtensionR18.coefficientMap ℚ K mat param x) := by
    change Psi (HeckeScalarExtensionR18.scalarExtension ℚ K mat param
      (1 ⊗ₜ[ℚ] x)) = _
    have hs := congrArg Psi
      (HeckeScalarExtensionR18.scalarExtension_tmul ℚ K mat param 1 x)
    exact hs.trans (congrArg Psi (one_smul K
      (HeckeScalarExtensionR18.coefficientMap ℚ K mat param x)))
  have hK : φ (Pi.single i 1) =
      Psi (HeckeScalarExtensionR18.coefficientMap ℚ K mat param x) := hr.trans hv
  have hs := hSquare
    (1 ⊗ₜ[K] HeckeScalarExtensionR18.coefficientMap ℚ K mat param x)
  rw [LinearMap.baseChange_tmul,
    HeckeScalarExtensionR18.scalarExtension_tmul, one_smul] at hs
  change MatrixComponentScalarExtensionR19.matrixDecomposition K ℂ n φ cmp
    (Pi.single i 1) = _
  rw [MatrixComponentScalarExtensionR19.matrixDecomposition_single_one, hK]
  exact hs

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


local notation "U" => CarterFiniteModelGeneratorConjugacyR18.generatorUnit
  C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl ext
local notation "cmp" => CarterFiniteModelCommutantR18.comparison
  C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (mat : CoxeterMatrix κ) (param : κ → ℚ)
  (eA : CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[ℚ]
    MatrixProduct (K := ℚ) n)
  (Psi : CoxeterHeckePresentationR2.Algebra
    (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) mat (fun i => algebraMap ℚ (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) (param i)) ≃ₐ[(FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB))]
      Representation.IntertwiningMap (Representation.coind (Subgroup.subtype (C.parabolic b J))
    (MonoidHom.comp
      (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J)
        (C.representative u) rho Xi hext hirr hB)
      (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ)))) (Representation.coind (Subgroup.subtype (C.parabolic b J))
    (MonoidHom.comp
      (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J)
        (C.representative u) rho Xi hext hirr hB)
      (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ)))))

local notation "qK" => fun i => algebraMap ℚ Kc (param i)
local notation "αK" => HeckeRationalActionRecognitionR18.rationalEquiv Kc mat param (RK) Psi
local notation "φK" => RationalHeckeCornerR2.matrixDecomposition n eA (RK) (αK)
local notation "φC" => MatrixComponentScalarExtensionR19.matrixDecomposition
  Kc ℂ n (φK) (cmp)

theorem block_commute_iff (Q : (Module.End ℂ CPC)ˣ)
    (hQ : Q.val = CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
      (hroot hstruct) (hg) F J hJ u hu rho Xi hext ext.z) (i : ι) :
    Commute (U).val (component n (RK) (φK) i 1).toLinearMap ↔
      Commute Q.val (component n (RC) (φC) i 1).toLinearMap := by
  have hU : (OM) (U).val = Q.val := congrArg Units.val
    (CarterFiniteModelGeneratorConjugacyR18.generatorUnit_map
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl ext Q hQ)
  have hc (T : Representation.IntertwiningMap (RK) (RK)) :
      (OM) T.toLinearMap = ((cmp) (1 ⊗ₜ[Kc] T)).toLinearMap := by
    exact (CarterFiniteModelCommutantR18.comparison_one_tmul_toLinearMap
      C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ T).symm
  exact MatrixComponentScalarExtensionR19.component_commute_iff
    Kc ℂ n (RK) (RC) (φK) (cmp) (OM)
    (CarterFiniteModelWordComparisonR18.operatorMap_injective
      C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ)
    hc (U).val Q.val hU i

variable (Phi : CoxeterHeckePresentationR2.Algebra ℂ mat
    (fun i => algebraMap (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) ℂ (algebraMap ℚ (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) (param i))) ≃ₐ[ℂ]
      Representation.IntertwiningMap (Representation.coind (Subgroup.subtype (C.parabolic b J))
    (MonoidHom.comp rho
      (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ)))) (Representation.coind (Subgroup.subtype (C.parabolic b J))
    (MonoidHom.comp rho
      (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ)))))
  (hSquare : ∀ z : ℂ ⊗[(FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB))]
      CoxeterHeckePresentationR2.Algebra (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) mat
        (fun i => algebraMap ℚ (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) (param i)),
    CarterFiniteModelCommutantR18.comparison
      C J F.phi (C.representative u) rho Xi hext hirr hB
      (original_geometry C hstruct hroot hlevi) hJ
        (Psi.toLinearMap.baseChange ℂ z) =
      Phi (HeckeScalarExtensionR18.scalarExtension (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) ℂ mat
        (fun i => algebraMap ℚ (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) (param i)) z))

include hSquare in
theorem complex_block_value (i : ι) :
    component n (RC) (φC) i 1 =
      Phi (HeckeScalarExtensionR18.coefficientMap Kc ℂ mat (qK)
        (HeckeScalarExtensionR18.coefficientMap ℚ Kc mat param
          (eA.symm (Pi.single i 1)))) := by
  exact scalar_block_value Kc n mat param eA Psi (cmp) Phi hSquare i

end Feit.CarterFiniteModelBlockReflectionR19
