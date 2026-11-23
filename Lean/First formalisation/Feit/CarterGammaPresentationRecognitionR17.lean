import Feit.CarterGammaWordEvaluationR17
import Feit.CarterGammaCoxeterPresentationR17

/-! The final presentation-recognition implication. The local braid-prefix
diamond remains explicit until the actual rank-two construction supplies it. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaPresentationRecognitionR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaWordMinimumR17
open CarterGammaSimpleReflectionPairsR17 CarterGammaCoxeterPresentationR17
open InvolutionWordLengthR17 ReducedWordEvaluationR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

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
  (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r)

local notation "s" => simple C hBN hroot hgeo longest J rho T hT
local notation "hs" => simple_square C hBN hroot hgeo longest J rho T hT
local notation "M" => matrix C hBN hroot hgeo longest J rho T hT hlin
local notation "F" => presentationMap C hBN hroot hgeo longest J rho T hT hlin

variable (hdiamond : BraidPrefixDiamond
  (simple C hBN hroot hgeo longest J rho T hT)
  (simple_square C hBN hroot hgeo longest J rho T hT)
  (CoxeterMatrix.simple (matrix C hBN hroot hgeo longest J rho T hT hlin)))

include hJ hext hgen hdiamond in
theorem presentationMap_injective : Function.Injective F := by
  intro x y hxy
  obtain ⟨a, ha⟩ := (M).toCoxeterSystem.wordProd_surjective x
  obtain ⟨b, hb⟩ := (M).toCoxeterSystem.wordProd_surjective y
  have hfa : F ((M).toCoxeterSystem.wordProd a) = wordElement s a :=
    presentationMap_word C hBN hroot hgeo longest J rho T hT hlin a
  have hfb : F ((M).toCoxeterSystem.wordProd b) = wordElement s b :=
    presentationMap_word C hBN hroot hgeo longest J rho T hT hlin b
  have hprod : wordElement s a = wordElement s b := by
    rw [← hfa, ← hfb, ha, hb]
    exact hxy
  have hev := CarterGammaWordEvaluationR17.eval_eq_of_wordElement_eq
    C hBN hroot hgeo longest J hJ rho T hT hext hgen (M).simple
    (fun i => (M).toCoxeterSystem.simple_mul_simple_self i) hdiamond a b hprod
  change (M).toCoxeterSystem.wordProd a = (M).toCoxeterSystem.wordProd b at hev
  exact ha.symm.trans (hev.trans hb)

def recognizedSystem : CoxeterSystem M (generated s) :=
  ⟨(MulEquiv.ofBijective F
    ⟨presentationMap_injective C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen hdiamond,
      presentationMap_surjective C hBN hroot hgeo longest J rho T hT hlin⟩).symm⟩

theorem recognizedSystem_simple (i : T) :
    (recognizedSystem C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen hdiamond).simple i =
      generator C hBN hroot hgeo longest J rho T hT i := by
  change F ((M).simple i) = generator C hBN hroot hgeo longest J rho T hT i
  exact presentationMap_simple C hBN hroot hgeo longest J rho T hT hlin i

end Feit.CarterGammaPresentationRecognitionR17
