import Feit.CarterGammaAlternatingBoundsR17
import Feit.InvolutionParabolicMinimumR17

/-! Two left descents characterize the longest element of an actual
two-generator parabolic. All lengths are minima in the full original
generated subgroup, and no Coxeter presentation is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaPairLongestR18
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaWordMinimumR17 CarterGammaWordShorteningR17
open CarterGammaAlternatingNormalFormsR17 CarterGammaAlternatingMinimumR17
open CarterGammaAlternatingBoundsR17
open InvolutionWordLengthR17 InvolutionReducedWordsR17
open InvolutionReducedPairWordsR17 InvolutionParabolicMinimumR17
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

theorem alternating_word_eq_at_order (q r : T) :
    wordElement s (CoxeterSystem.alternatingWord q r (orderOf (s q * s r))) =
      wordElement s (CoxeterSystem.alternatingWord r q (orderOf (s q * s r))) := by
  apply Subtype.ext
  change CoxeterHeckePresentationR2.word s
      (CoxeterSystem.alternatingWord q r (orderOf (s q * s r))) =
    CoxeterHeckePresentationR2.word s
      (CoxeterSystem.alternatingWord r q (orderOf (s q * s r)))
  exact (word_alternating_map s q r _).trans
    ((TwoInvolutionAlternatingCollisionR17.alternating_eq_at_order
      (s q) (s r) (hs q) (hs r)).trans (word_alternating_map s r q _).symm)

include hJ hext hgen in
theorem alternating_length_eq_order_of_two_left_descents (q r : T) (n : ℕ)
    (hred : IsReduced s hs (CoxeterSystem.alternatingWord q r n))
    (hq : length s hs (wordElement s [q] *
      wordElement s (CoxeterSystem.alternatingWord q r n)) <
        length s hs (wordElement s (CoxeterSystem.alternatingWord q r n)))
    (hr : length s hs (wordElement s [r] *
      wordElement s (CoxeterSystem.alternatingWord q r n)) <
        length s hs (wordElement s (CoxeterSystem.alternatingWord q r n))) :
    n = orderOf (s q * s r) := by
  have hle := reduced_alternating_length_le
    C hBN hroot hgeo longest J rho T hT q r n hred
  by_contra hne
  have hn : n + 1 ≤ orderOf (s q * s r) := by omega
  have hsucc := length_alternating
    C hBN hroot hgeo longest J hJ rho T hT hext hgen q r (n + 1) hn
  have he : wordElement s ((if Even n then r else q) ::
      CoxeterSystem.alternatingWord q r n) =
      wordElement s [if Even n then r else q] *
        wordElement s (CoxeterSystem.alternatingWord q r n) :=
    wordElement_append s [if Even n then r else q]
      (CoxeterSystem.alternatingWord q r n)
  rw [CoxeterSystem.alternatingWord_succ', he] at hsucc
  change length s hs (wordElement s (CoxeterSystem.alternatingWord q r n)) =
    (CoxeterSystem.alternatingWord q r n).length at hred
  rw [CoxeterSystem.length_alternatingWord] at hred
  by_cases hp : Even n
  · simp only [if_pos hp] at hsucc
    omega
  · simp only [if_neg hp] at hsucc
    omega

include hJ hext hgen in
theorem eq_alternating_of_two_left_descents (q r : T) (v : H)
    (hv : v ∈ parabolic s ({q, r} : Set T))
    (hq : length s hs (wordElement s [q] * v) < length s hs v)
    (hr : length s hs (wordElement s [r] * v) < length s hs v) :
    v = wordElement s (CoxeterSystem.alternatingWord q r (orderOf (s q * s r))) ∧
      v = wordElement s (CoxeterSystem.alternatingWord r q (orderOf (s q * s r))) ∧
      length s hs v = orderOf (s q * s r) := by
  obtain ⟨a, ha, he, hred⟩ := exists_reduced_parabolic_word s hs
    (exists_reduced_sublist C hBN hroot hgeo longest J hJ rho T hT hext hgen)
    ({q, r} : Set T) v hv
  have hmem : ∀ i ∈ a, i = q ∨ i = r := by
    intro i hi
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ha i hi
  have hvlen : length s hs v = a.length := by
    change length s hs (wordElement s a) = a.length at hred
    rwa [he] at hred
  have hc := alternating_word_eq_at_order C hBN hroot hgeo longest J rho T hT q r
  rcases reduced_pair_eq_alternating s hs q r a hmem hred with hw | hw
  · have hvalue := (congrArg (wordElement s) hw).symm.trans he
    have hn := alternating_length_eq_order_of_two_left_descents
      C hBN hroot hgeo longest J hJ rho T hT hext hgen q r a.length
      (Eq.mp (congrArg (IsReduced s hs) hw) hred)
      (by simpa only [hvalue] using hq) (by simpa only [hvalue] using hr)
    rw [hn] at hvalue
    exact ⟨hvalue.symm, hvalue.symm.trans hc, hvlen.trans hn⟩
  · have hvalue := (congrArg (wordElement s) hw).symm.trans he
    have hn := alternating_length_eq_order_of_two_left_descents
      C hBN hroot hgeo longest J hJ rho T hT hext hgen r q a.length
      (Eq.mp (congrArg (IsReduced s hs) hw) hred)
      (by simpa only [hvalue] using hr) (by simpa only [hvalue] using hq)
    rw [TwoInvolutionAlternatingCollisionR17.reverse_product_eq_inv
      (s q) (s r) (hs q) (hs r), orderOf_inv] at hn
    rw [hn] at hvalue
    exact ⟨hvalue.symm.trans hc.symm, hvalue.symm, hvlen.trans hn⟩

end Feit.CarterGammaPairLongestR18
