import Feit.CarterGammaCoxeterSystemR18
import Mathlib.GroupTheory.Coxeter.Length

/-! The constructed relative Coxeter system has the original literal word
products and minimum word length. Its reduced words are consequently exactly
the reduced words already used for the original Gamma operators. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaCoxeterWordsR18
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaWordMinimumR17
open CarterGammaCoxeterPresentationR17 CarterGammaCoxeterSystemR18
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
  (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
  (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
  (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r)

local notation "s" => simple C hBN hroot hgeo longest J rho T hT
local notation "hs" => simple_square C hBN hroot hgeo longest J rho T hT
local notation "cs" =>
  system C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen

theorem system_wordProd (word : List T) :
    (cs).wordProd word = wordElement s word := by
  induction word with
  | nil =>
    rw [CoxeterSystem.wordProd_nil]
    rfl
  | cons i word ih =>
    rw [CoxeterSystem.wordProd_cons,
      system_simple C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen, ih]
    apply Subtype.ext
    rfl

theorem system_length (w : generated s) :
    (cs).length w = InvolutionWordLengthR17.length s hs w := by
  apply le_antisymm
  · obtain ⟨word, hw, hlen⟩ := exists_reduced s hs w
    have h := (cs).length_wordProd_le word
    rw [system_wordProd C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen,
      hw, hlen] at h
    exact h
  · obtain ⟨word, hred, hw⟩ := (cs).exists_isReduced w
    have hw' : wordElement s word = w :=
      (system_wordProd C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen word).symm.trans
        hw.symm
    have hr := hred.eq
    rw [← hw] at hr
    have h := length_word_le s hs word
    rw [hw', ← hr] at h
    exact h

theorem system_isReduced_iff (word : List T) :
    (cs).IsReduced word ↔ InvolutionReducedWordsR17.IsReduced s hs word := by
  change (cs).length ((cs).wordProd word) = word.length ↔
    InvolutionWordLengthR17.length s hs (wordElement s word) = word.length
  rw [system_wordProd C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen,
    system_length C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen]

end Feit.CarterGammaCoxeterWordsR18
