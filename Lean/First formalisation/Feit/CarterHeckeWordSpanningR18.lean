import Feit.CarterGammaBraidDiamondR18
import Feit.CarterGammaWordEvaluationR17
import Feit.CarterGammaCoxeterPresentationR17
import Feit.HeckeReducedWordSpanningR18

/-! The literal Hecke presentation for the actual relative family is spanned
by any chosen actual reduced words. Both word independence and the simple
length dichotomy are derived from the original reflection geometry. No
Coxeter-basis input is used. -/
noncomputable section
open scoped Classical
namespace Feit.CarterHeckeWordSpanningR18
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaWordMinimumR17
open CarterGammaCoxeterPresentationR17 InvolutionWordLengthR17
open InvolutionReducedWordsR17 ReducedWordEvaluationR17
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

variable (R : Type*) [CommRing R] (param : T → R)

theorem quotient_alternating_braid (i j : T) :
    eval (CoxeterHeckePresentationR2.generator R M param)
        (CoxeterSystem.alternatingWord i j (orderOf (s i * s j))) =
      eval (CoxeterHeckePresentationR2.generator R M param)
        (CoxeterSystem.alternatingWord j i (orderOf (s i * s j))) := by
  change eval (CoxeterHeckePresentationR2.generator R M param)
      (CoxeterSystem.alternatingWord i j (M i j)) =
    eval (CoxeterHeckePresentationR2.generator R M param)
      (CoxeterSystem.alternatingWord j i (M i j))
  have h := CoxeterHeckePresentationR2.braid R M param i j
  change eval (CoxeterHeckePresentationR2.generator R M param)
      (CoxeterSystem.alternatingWord i j (M i j)) =
    eval (CoxeterHeckePresentationR2.generator R M param)
      (CoxeterSystem.alternatingWord j i (M j i)) at h
  rw [(M).symmetric j i] at h
  exact h

include hJ hext hgen in
theorem reduced_word_eval (a b : List T)
    (ha : IsReduced s hs a) (hb : IsReduced s hs b)
    (he : wordElement s a = wordElement s b) :
    CoxeterHeckePresentationR2.word (CoxeterHeckePresentationR2.generator R M param) a =
      CoxeterHeckePresentationR2.word (CoxeterHeckePresentationR2.generator R M param) b :=
  CarterGammaBraidDiamondR18.eval_eq_of_reduced
    C hBN hroot hgeo longest J hJ rho T hT hext hgen
    (CoxeterHeckePresentationR2.generator R M param)
    (fun i j _ => quotient_alternating_braid C hBN hroot hgeo longest J rho T hT hlin
      R param i j) a b ha hb he

include hJ hext hgen in
theorem span_reduced_eq_top
    (reduced : generated s → List T)
    (hword : ∀ w, wordElement s (reduced w) = w)
    (hred : ∀ w, IsReduced s hs (reduced w)) :
    HeckeReducedWordSpanningR18.reducedSpan R M param s reduced = ⊤ :=
  HeckeReducedWordSpanningR18.span_reduced_eq_top R M param s hs reduced hword hred
    (CarterGammaWordEvaluationR17.length_simple_mul_dichotomy
      C hBN hroot hgeo longest J hJ rho T hT hext hgen)
    (reduced_word_eval C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen R param)

end Feit.CarterHeckeWordSpanningR18
