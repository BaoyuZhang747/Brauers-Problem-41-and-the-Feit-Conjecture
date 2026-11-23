import Feit.CarterGammaWordShorteningR17
import Feit.InvolutionReducedPairWordsR17
import Feit.CarterGammaAlternatingNormalFormsR17

/-! Literal two-simple-reflection alternating words up to the actual product
order are globally reduced. The proof uses an actual reduced sublist and
the unequal alternating normal form, without a Coxeter presentation. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaAlternatingMinimumR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaWordMinimumR17 CarterGammaWordShorteningR17
open CarterGammaSimpleReflectionPairsR17 CarterGammaAlternatingNormalFormsR17
open InvolutionWordLengthR17 InvolutionReducedWordsR17 InvolutionReducedPairWordsR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

private theorem mem_alternating {B : Type*} (q r : B) (n : ℕ) (i : B)
    (hi : i ∈ CoxeterSystem.alternatingWord q r n) : i = q ∨ i = r := by
  induction n generalizing q r with
  | zero => simp [CoxeterSystem.alternatingWord] at hi
  | succ n ih =>
    simp only [CoxeterSystem.alternatingWord_succ, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | hi
    · exact (ih r q hi).symm
    · exact Or.inr hi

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
theorem alternating_reduced (q r : T) (n : ℕ)
    (hm : n ≤ orderOf (s q * s r)) :
    IsReduced s hs (CoxeterSystem.alternatingWord q r n) := by
  obtain ⟨v, hsub, he, hred⟩ := exists_reduced_sublist
    C hBN hroot hgeo longest J hJ rho T hT hext hgen
      (CoxeterSystem.alternatingWord q r n)
  have hle : v.length ≤ n := by
    simpa only [CoxeterSystem.length_alternatingWord] using hsub.length_le
  by_contra hn
  have hlt : v.length < n := by
    have hne : v.length ≠ n := by
      intro heq
      apply hn
      change length s hs (wordElement s (CoxeterSystem.alternatingWord q r n)) =
        (CoxeterSystem.alternatingWord q r n).length
      rw [← he, hred, heq, CoxeterSystem.length_alternatingWord]
    omega
  have hmem : ∀ i ∈ v, i = q ∨ i = r := by
    intro i hi
    exact mem_alternating q r n i (hsub.subset hi)
  have hneq := CarterGammaAlternatingNormalFormsR17.alternating_ne_shorter
    C hBN hroot hgeo longest J rho T hT q r n v.length hlt hm
  have hvalue : CoxeterHeckePresentationR2.word
      (simpleReflection C hBN hroot hgeo longest J rho T hT) v =
      CoxeterHeckePresentationR2.word
        (simpleReflection C hBN hroot hgeo longest J rho T hT)
          (CoxeterSystem.alternatingWord q r n) := congrArg Subtype.val he
  rcases reduced_pair_eq_alternating s hs q r v hmem hred with hv | hv
  · apply hneq.1
    exact hvalue.symm.trans (congrArg
      (CoxeterHeckePresentationR2.word (simpleReflection C hBN hroot hgeo longest J rho T hT)) hv)
  · apply hneq.2
    exact hvalue.symm.trans (congrArg
      (CoxeterHeckePresentationR2.word (simpleReflection C hBN hroot hgeo longest J rho T hT)) hv)

include hJ hext hgen in
theorem length_alternating (q r : T) (n : ℕ) (hm : n ≤ orderOf (s q * s r)) :
    length s hs (wordElement s (CoxeterSystem.alternatingWord q r n)) = n := by
  have h := alternating_reduced C hBN hroot hgeo longest J hJ rho T hT hext hgen q r n hm
  change length s hs (wordElement s (CoxeterSystem.alternatingWord q r n)) =
    (CoxeterSystem.alternatingWord q r n).length at h
  simpa only [CoxeterSystem.length_alternatingWord] using h

end Feit.CarterGammaAlternatingMinimumR17
