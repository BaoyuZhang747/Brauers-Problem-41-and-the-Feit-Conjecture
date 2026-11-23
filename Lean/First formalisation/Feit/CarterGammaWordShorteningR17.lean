import Feit.CarterGammaSimpleLengthR17
import Feit.InvolutionReducedWordsR17
import Mathlib.Data.List.Induction

/-! Nonminimal actual reflection words shorten without introducing a letter.
Repeated shortening produces a reduced sublist with the same original product;
no exchange condition or Coxeter presentation is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaWordShorteningR17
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
local notation "A" => actionHom C hBN hroot hgeo longest J rho T hT
local notation "R" => reflectionElement C hBN hroot hgeo longest J hJ rho T hT hext hgen

include hJ hext hgen in
theorem exists_shorter_sublist (word : List T) (hn : ¬ IsReduced s hs word) :
    ∃ shorter : List T, shorter.Sublist word ∧ shorter.length < word.length ∧
      wordElement s shorter = wordElement s word := by
  revert hn
  induction word using List.reverseRecOn with
  | nil =>
    intro hn
    exact (hn (Nat.eq_zero_of_le_zero (length_word_le s hs []))).elim
  | append_singleton word i ih =>
    intro hn
    by_cases hred : IsReduced s hs word
    · have happ : wordElement s (word ++ [i]) =
          wordElement s word * R i (hT i i.property) := by
        apply Subtype.ext
        simp [wordElement, wordProd, reflectionElement, simple, List.prod_append]
      have hneg : A (wordElement s word) i ∉ positiveRelativeGamma C hgeo longest J rho := by
        intro hp
        have hstep := length_mul_simple C hBN hroot hgeo longest J hJ rho T hT hext hgen
          (wordElement s word) i
        rw [if_pos hp, ← happ] at hstep
        apply hn
        change length s hs (wordElement s (word ++ [i])) = (word ++ [i]).length
        rw [hstep, hred]
        simp
      have hnegword : (word.map (fun j : T => action C hBN hroot hgeo longest J rho j
          (hT j j.property))).prod i ∉ positiveRelativeGamma C hgeo longest J rho := by
        rw [← actionHom_word]
        exact hneg
      obtain ⟨j, hj, he⟩ := CarterGammaWordDeletionR17.erase_of_negative
        C hBN hroot hgeo longest J hJ rho T hT hext word i (hT i i.property)
          (hext i i.property).1 hnegword
      refine ⟨word.eraseIdx j,
        (List.eraseIdx_sublist word j).trans (List.sublist_append_left word [i]), ?_, ?_⟩
      · have hlen := List.length_eraseIdx_add_one hj
        simp only [List.length_append, List.length_singleton]
        omega
      · apply Subtype.ext
        change wordProd s (word.eraseIdx j) = wordProd s (word ++ [i])
        change wordProd s (word.eraseIdx j) = wordProd s word * s i at he
        rw [he]
        simp [wordProd, List.prod_append]
    · obtain ⟨shorter, hsub, hlt, he⟩ := ih hred
      refine ⟨shorter ++ [i], hsub.append_right [i], ?_, ?_⟩
      · simpa only [List.length_append, List.length_singleton] using Nat.add_lt_add_right hlt 1
      · simp only [wordElement_append, he]

include hJ hext hgen in
theorem exists_reduced_sublist (word : List T) :
    ∃ reduced : List T, reduced.Sublist word ∧
      wordElement s reduced = wordElement s word ∧ IsReduced s hs reduced := by
  suffices ∀ n, ∀ w : List T, w.length = n →
      ∃ reduced : List T, reduced.Sublist w ∧
        wordElement s reduced = wordElement s w ∧ IsReduced s hs reduced by
    exact this word.length word rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hn
    by_cases hred : IsReduced s hs w
    · exact ⟨w, List.Sublist.refl w, rfl, hred⟩
    · obtain ⟨shorter, hsub, hlt, he⟩ := exists_shorter_sublist
        C hBN hroot hgeo longest J hJ rho T hT hext hgen w hred
      obtain ⟨reduced, hsub', he', hred'⟩ := ih shorter.length (by omega) shorter rfl
      exact ⟨reduced, hsub'.trans hsub, he'.trans he, hred'⟩

end Feit.CarterGammaWordShorteningR17
