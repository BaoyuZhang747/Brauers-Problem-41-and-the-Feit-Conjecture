import Feit.InvolutionWordEvaluationR17
import Feit.CarterGammaSimpleLengthR17

/-! Actual Gamma length dichotomy and arbitrary-word evaluation, with the
local braid-prefix diamond still explicit until its rank-two construction. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaWordEvaluationR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaWordMinimumR17
open CarterGammaWordActionR17 CarterGammaLengthSignR17 CarterGammaSimpleLengthR17
open InvolutionWordLengthR17 InvolutionReducedWordsR17 ReducedWordEvaluationR17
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

include hJ hext hgen in
theorem length_simple_mul_dichotomy (i : T) (w : H) :
    length s hs (wordElement s [i] * w) = length s hs w + 1 ∨
    length s hs (wordElement s [i] * w) + 1 = length s hs w := by
  have he : wordElement s [i] = R i (hT i i.property) := by
    apply Subtype.ext
    simp [wordElement, wordProd, reflectionElement, simple]
  have hsq := reflectionElement_square C hBN hroot hgeo longest J hJ rho T hT hext hgen
    i (hT i i.property)
  have hi : (R i (hT i i.property))⁻¹ = R i (hT i i.property) :=
    (eq_inv_of_mul_eq_one_left hsq).symm
  have hlen := length_inv s hs (w⁻¹ * R i (hT i i.property))
  rw [mul_inv_rev, inv_inv, hi] at hlen
  by_cases hp : A w⁻¹ i ∈ positiveRelativeGamma C hgeo longest J rho
  · have h := positive_step_exact C hBN hroot hgeo longest J hJ rho T hT hext hgen w⁻¹ i hp
    rw [← hlen, length_inv] at h
    exact Or.inl (by simpa only [he] using h)
  · have h := negative_step_exact C hBN hroot hgeo longest J hJ rho T hT hext hgen w⁻¹ i hp
    rw [← hlen, length_inv] at h
    exact Or.inr (by simpa only [he] using h)

include hJ hext hgen in
theorem eval_eq_of_wordElement_eq {V : Type*} [Monoid V] (t : T → V)
    (ht : ∀ i, t i * t i = 1) (hdiamond : BraidPrefixDiamond s hs t)
    (a b : List T) (he : wordElement s a = wordElement s b) :
    eval t a = eval t b :=
  InvolutionWordEvaluationR17.eval_eq_of_wordElement_eq s hs t ht hdiamond
    (length_simple_mul_dichotomy C hBN hroot hgeo longest J hJ rho T hT hext hgen) a b he

end Feit.CarterGammaWordEvaluationR17
