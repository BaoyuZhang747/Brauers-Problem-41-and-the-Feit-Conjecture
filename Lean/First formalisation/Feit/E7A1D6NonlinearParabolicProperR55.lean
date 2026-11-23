import Feit.E7A1D6NonlinearHeckeFieldR55
import Feit.E8InvertedOriginalParabolicProperR50

/-! The SAME actual nonlinear Hecke family already has three generators.
One is a retained relative reflection outside the original parabolic. Its
existing generic properness theorem removes the separate properness input;
no new family, generator, root classification or character is chosen. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6NonlinearParabolicProperR55
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k]
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

theorem original_nonlinear_parabolic_proper
    (hproduct : ReducedWordProductSignature C p) (pin : SplitFieldPinning C k)
    (data : E7A1D6NonlinearHeckeFieldR55.HeckeData
      C hstruct hroot hlevi (k := k) J hJ rho) :
    C.parabolic b J < ⊤ := by
  let family := CarterOriginalSimpleFamilyR55.original_simple_family
    C hstruct.2.2.2.2.1 (hroot hstruct) (original_geometry C hstruct hroot hlevi)
    (allBaseChoices C) J hJ rho
  have hne : family.T.Nonempty :=
    ⟨(data.generatorIndex.symm 0).val, (data.generatorIndex.symm 0).property⟩
  exact E8InvertedOriginalParabolicProperR50.original_parabolic_proper
    C hstruct.2.2.2.2.1 (hproduct hstruct) (hroot hstruct)
    (original_geometry C hstruct hroot hlevi) (allBaseChoices C) pin
    J hJ rho family.T family.hT hne

end Feit.E7A1D6NonlinearParabolicProperR55
