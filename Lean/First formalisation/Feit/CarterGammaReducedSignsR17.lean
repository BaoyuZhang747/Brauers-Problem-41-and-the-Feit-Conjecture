import Feit.CarterGammaSimpleLengthR17
import Feit.InvolutionReducedWordsR17

/-! A reduced literal simple word has the positive inverse-tail image
needed for actual projective operator multiplication. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaReducedSignsR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaWordMinimumR17
open CarterGammaWordActionR17 CarterGammaLengthSignR17 CarterGammaSimpleLengthR17
open InvolutionWordLengthR17 InvolutionReducedWordsR17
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
local notation "H" => generated s
local notation "A" => actionHom C hBN hroot hgeo longest J rho T hT
local notation "R" => reflectionElement C hBN hroot hgeo longest J hJ rho T hT hext hgen

theorem wordElement_cons_reflection (i : T) (word : List T) :
    wordElement s (i :: word) = R i (hT i i.property) * wordElement s word := by
  apply Subtype.ext
  simp [wordElement, wordProd, reflectionElement, simple]

theorem length_left_simple (w : H) (i : T) :
    length s hs (R i (hT i i.property) * w) =
      if A w⁻¹ i ∈ positiveRelativeGamma C hgeo longest J rho
        then length s hs w + 1 else length s hs w - 1 := by
  have hi : (R i (hT i i.property))⁻¹ = R i (hT i i.property) :=
    (eq_inv_of_mul_eq_one_left (reflectionElement_square
      C hBN hroot hgeo longest J hJ rho T hT hext hgen i (hT i i.property))).symm
  calc
    length s hs (R i (hT i i.property) * w) =
        length s hs (R i (hT i i.property) * w)⁻¹ := (length_inv s hs _).symm
    _ = length s hs (w⁻¹ * R i (hT i i.property)) := by rw [mul_inv_rev, hi]
    _ = if A w⁻¹ i ∈ positiveRelativeGamma C hgeo longest J rho
        then length s hs w⁻¹ + 1 else length s hs w⁻¹ - 1 :=
      length_mul_simple C hBN hroot hgeo longest J hJ rho T hT hext hgen w⁻¹ i
    _ = _ := by rw [length_inv]

include hJ hext hgen in
theorem positive_inverse_tail_of_reduced (i : T) (word : List T)
    (hred : IsReduced s hs (i :: word)) :
    A (wordElement s word)⁻¹ i ∈ positiveRelativeGamma C hgeo longest J rho := by
  have ht : IsReduced s hs word :=
    (reduced_append_parts s hs [i] word (by simpa using hred)).2.1
  by_contra hn
  have hstep := length_left_simple C hBN hroot hgeo longest J hJ rho T hT hext hgen
    (wordElement s word) i
  rw [if_neg hn, ← wordElement_cons_reflection] at hstep
  change length s hs (wordElement s (i :: word)) = (i :: word).length at hred
  change length s hs (wordElement s word) = word.length at ht
  simp only [List.length_cons] at hred
  omega

end Feit.CarterGammaReducedSignsR17
