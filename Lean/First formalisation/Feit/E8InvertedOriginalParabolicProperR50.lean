import Feit.F4MiddleLeviFixedPairGeometryR31
import Feit.CarterGammaAlternatingNormalFormsR17

/-! Properness for the SAME original HC parabolic follows from any member
of its actual relative simple-root family. Both nontriviality of the actual
reflection and the generic stable-pair properness theorem are retained.
Nonemptiness is read from the concrete original relative root system;
no properness conclusion or new root theory is supplied as background. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8InvertedOriginalParabolicProperR50
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaSimpleReflectionPairsR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
  (longest : SubsystemLongestChoices C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)

include hBN hproduct hroot pin in
theorem original_parabolic_proper (J : Finset I) (hJ : J ⊆ b.support)
    {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (T : Finset (X ⧸ C.rootSpan J))
    (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
    (hne : T.Nonempty) : C.parabolic b J < ⊤ := by
  obtain ⟨q,hq⟩ := hne
  let i : T := ⟨q,hq⟩
  exact F4MiddleLeviFixedPairGeometryR31.parabolic_lt_top_of_pairStabilizes
    C hBN hproduct hroot (CarterOffGammaRawReverseR15.standardGeometry C hgeo) pin J hJ rho
    (simpleReflection C hBN hroot hgeo longest J rho T hT i)
    (chosen_pair C hBN hroot hgeo longest J rho i (hT i i.property))
    (CarterGammaAlternatingNormalFormsR17.simpleReflection_ne_one
      C hBN hroot hgeo longest J rho T hT i)

set_option pp.maxSteps 20000 in
#check original_parabolic_proper
end Feit.E8InvertedOriginalParabolicProperR50
