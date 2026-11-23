import Feit.InvolutionParabolicDiamondR18
import Feit.CarterGammaPairLongestR18

/-! The actual relative reflection family satisfies the braid-prefix
diamond whenever the target generators satisfy the corresponding braid
relations. The parabolic and longest-pair premises are proved here from
the actual reflection geometry; the target is an arbitrary monoid. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaBraidDiamondR18
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17
open CarterGammaWordMinimumR17 CarterGammaWordShorteningR17
open CarterGammaPairLongestR18 InvolutionWordLengthR17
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
  (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
  (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r)

local notation "s" => simple C hBN hroot hgeo longest J rho T hT
local notation "hs" => simple_square C hBN hroot hgeo longest J rho T hT

include hJ hext hgen in
theorem braidPrefixDiamond {V : Type*} [Monoid V] (t : T → V)
    (hbraid : ∀ i j : T, i ≠ j →
      eval t (CoxeterSystem.alternatingWord i j (orderOf (s i * s j))) =
        eval t (CoxeterSystem.alternatingWord j i (orderOf (s i * s j)))) :
    BraidPrefixDiamond s hs t := by
  apply InvolutionParabolicDiamondR18.braidPrefixDiamond s hs t
    (exists_reduced_sublist C hBN hroot hgeo longest J hJ rho T hT hext hgen)
    (fun i j => orderOf (s i * s j))
  · intro i j _hij v hv hi hj
    exact eq_alternating_of_two_left_descents
      C hBN hroot hgeo longest J hJ rho T hT hext hgen i j v hv hi hj
  · exact hbraid

include hJ hext hgen in
theorem eval_eq_of_reduced {V : Type*} [Monoid V] (t : T → V)
    (hbraid : ∀ i j : T, i ≠ j →
      eval t (CoxeterSystem.alternatingWord i j (orderOf (s i * s j))) =
        eval t (CoxeterSystem.alternatingWord j i (orderOf (s i * s j))))
    (a b : List T) (ha : IsReduced s hs a) (hb : IsReduced s hs b)
    (he : wordElement s a = wordElement s b) : eval t a = eval t b :=
  ReducedWordEvaluationR17.eval_eq_of_reduced s hs t
    (braidPrefixDiamond C hBN hroot hgeo longest J hJ rho T hT hext hgen t hbraid)
    a b ha hb he

end Feit.CarterGammaBraidDiamondR18
