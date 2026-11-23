import Feit.CarterFiniteModelCorrectedComparisonR18
import Feit.CarterFiniteModelReturnWitnessR17

/-! The SAME constructed extension's distinguished generator is carried to
the original corrected operator, hence to the SAME original unit Q whenever
its already-derived value is recorded. No extension or unit is reselected. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterFiniteModelExtensionComparisonR18
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterOffGammaRawReverseR15
open CyclicLiftFiniteCyclotomicModelR16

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
local notation "e" => CarterFiniteModelGeneratorComparisonR18.comparison
  C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ
local notation "CP" => standardInducedSpace C (standardGeometry C (hg)) J hJ rho

theorem extension_generator :
    (e).conj ((ext.E (CyclicAutomorphismRepresentationR14.generatorElement F.phi)).baseChange ℂ) =
      CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
        (hroot hstruct) (hg) F J hJ u hu rho Xi hext ext.z := by
  have hbase := congrArg (LinearMap.baseChange ℂ) ext.generator
  have hconj := congrArg (fun T => (e).conj T) hbase
  exact hconj.trans (CarterFiniteModelCorrectedComparisonR18.corrected_conjugate
    C hstruct.2.2.2.2.1 (hroot hstruct) (hg) F J hJ u hu rho Xi hext hirr hB ext.z)

theorem extension_generator_eq_unit (Q : (Module.End ℂ CP)ˣ)
    (hQ : Q.val = CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
      (hroot hstruct) (hg) F J hJ u hu rho Xi hext ext.z) :
    (e).conj ((ext.E (CyclicAutomorphismRepresentationR14.generatorElement F.phi)).baseChange ℂ) =
      Q.val := by
  exact (extension_generator C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl ext).trans hQ.symm

end Feit.CarterFiniteModelExtensionComparisonR18
