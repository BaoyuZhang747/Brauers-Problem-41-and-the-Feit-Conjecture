import Feit.CarterGammaOriginalFieldEvaluatorR28
import Feit.HeckePrescribedSplittingInputR28

/-! Construct the Weyl-parameter scope on the SAME generated relative
reflection group. The retained original evaluator supplies one positive
exponent family and its conjugacy equalities; finiteness follows from the
actual finite ambient group. No Coxeter system, exponent family or completed
scope is an input. Original root/HC interpretation of the precise q-power
and normalized-family inputs remains explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.CarterOriginalWeylParameterScopeR55
open Representation
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterGammaWordMinimumR17
open CarterGammaCoxeterSystemR18 InvolutionWordLengthR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17
open CarterOriginalNormalizedHeckeInputR28 CarterGammaFieldPowerInputR28
open HeckePrescribedSplittingInputR28

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
  (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
  (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
  (hgen : ∀ q ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T q)

local notation "M" => CarterGammaCoxeterPresentationR17.matrix
  C hBN hroot hgeo longest J rho T hT hlin
local notation "cs" => system C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
local notation "R" => CarterOriginalCommutantInterfaceR25.action
  C (standardGeometry C hgeo) J hJ rho

/-- The exact actual generated system satisfies every scope clause for one
exponent family chosen from the SAME original normalized parameters. -/
theorem exists_same_scope {k : Type*} [Field k] [Fintype k]
    (A : T → IntertwiningMap R R) (param : T → ℚ)
    (hSource : NormalizedSupportedFamily C hBN hroot hgeo longest J hJ rho T hT hlin A param)
    (hPower : PositiveIntegralFieldPowers (Fintype.card k) param)
    (hEdges : ∀ i j : T, i ≠ j →
      M i j = 2 ∨ M i j = 3 ∨ M i j = 4 ∨ M i j = 6) :
    ∃ a : T → ℕ, WeylParameterScope (cs) (Fintype.card k) a param := by
  obtain ⟨a, _Psi, ha, hparam, _hodd, hconj, _hPsi⟩ :=
    CarterGammaOriginalFieldEvaluatorR28.exists_same_exponents_and_evaluation
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
      (k := k) A param hSource hPower
  refine ⟨a, inferInstance, inferInstance, Fintype.one_lt_card, hEdges, ha, ?_, hparam⟩
  intro i j hij
  exact hconj i j (isConj_iff.mpr hij)

end Feit.CarterOriginalWeylParameterScopeR55
