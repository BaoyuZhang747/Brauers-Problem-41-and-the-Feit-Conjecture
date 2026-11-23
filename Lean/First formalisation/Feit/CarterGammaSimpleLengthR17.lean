import Feit.CarterGammaLengthSignR17

/-! Simple relative reflections change the actual minimum length by one,
with the direction determined by the original positive Gamma image. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaSimpleLengthR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaWordMinimumR17
open CarterGammaWordActionR17 CarterGammaLengthSignR17 InvolutionWordLengthR17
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

theorem simple_length_le (i : T) : length s hs (R i (hT i i.property)) ≤ 1 := by
  have he : wordElement s [i] = R i (hT i i.property) := by
    apply Subtype.ext
    simp [wordElement, wordProd, reflectionElement, simple]
  have h := length_word_le s hs [i]
  rwa [he] at h

theorem negative_step_exact (w : H) (i : T)
    (hn : A w i ∉ positiveRelativeGamma C hgeo longest J rho) :
    length s hs (w * R i (hT i i.property)) + 1 = length s hs w := by
  have hlt := length_mul_reflection_lt_of_negative C hBN hroot hgeo longest J hJ rho T hT hext hgen
    w i (hT i i.property) (hext i i.property).1 hn
  have hbound := length_mul_le s hs (w * R i (hT i i.property)) (R i (hT i i.property))
  have hsq := reflectionElement_square C hBN hroot hgeo longest J hJ rho T hT hext hgen
    i (hT i i.property)
  rw [mul_assoc, hsq, mul_one] at hbound
  have hslen := simple_length_le C hBN hroot hgeo longest J hJ rho T hT hext hgen i
  omega

theorem positive_step_exact (w : H) (i : T)
    (hp : A w i ∈ positiveRelativeGamma C hgeo longest J rho) :
    length s hs (w * R i (hT i i.property)) = length s hs w + 1 := by
  have hm : A w i ∈ relativeGamma C hgeo longest J rho := by
    rw [← actionHom_image C hBN hroot hgeo longest J rho T hT w]
    exact ⟨i, hT i i.property, rfl⟩
  have hn : A (w * R i (hT i i.property)) i ∉ positiveRelativeGamma C hgeo longest J rho := by
    rw [map_mul]
    change A w (A (R i (hT i i.property)) i) ∉ positiveRelativeGamma C hgeo longest J rho
    change A w (action C hBN hroot hgeo longest J rho i (hT i i.property) i) ∉
      positiveRelativeGamma C hgeo longest J rho
    rw [action_neg, map_neg]
    intro hneg
    exact CarterGammaPositivePartitionR16.not_both_positive
      C hBN hroot hgeo longest J hJ rho (A w i) hm ⟨hp, hneg⟩
  have hback := negative_step_exact C hBN hroot hgeo longest J hJ rho T hT hext hgen
    (w * R i (hT i i.property)) i hn
  have hsq := reflectionElement_square C hBN hroot hgeo longest J hJ rho T hT hext hgen
    i (hT i i.property)
  rw [mul_assoc, hsq, mul_one] at hback
  exact hback.symm

theorem length_mul_simple (w : H) (i : T) :
    length s hs (w * R i (hT i i.property)) =
      if A w i ∈ positiveRelativeGamma C hgeo longest J rho
        then length s hs w + 1 else length s hs w - 1 := by
  by_cases hp : A w i ∈ positiveRelativeGamma C hgeo longest J rho
  · rw [if_pos hp]
    exact positive_step_exact C hBN hroot hgeo longest J hJ rho T hT hext hgen w i hp
  · rw [if_neg hp]
    have h := negative_step_exact C hBN hroot hgeo longest J hJ rho T hT hext hgen w i hp
    omega

end Feit.CarterGammaSimpleLengthR17
