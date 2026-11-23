import Feit.CarterGammaWordActionR17
import Feit.CarterGammaWordDeletionR17

/-! Genuine relative length detects the sign of the original Gamma image.
Length is the proved minimum of literal extreme-reflection words, with no
Coxeter presentation or comparison to ambient length assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaLengthSignR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaReflectionGenerationR17
open CarterGammaWordMinimumR17 CarterGammaWordActionR17 InvolutionWordLengthR17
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

def reflectionElement (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho) : H :=
  ⟨chosenWeyl C hBN hroot hgeo longest J rho q hq, by
    rw [generated_eq]
    exact all_mem C hBN hroot hgeo longest J hJ rho T hT hext hgen q hq⟩

theorem reflectionElement_square (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho) :
    reflectionElement C hBN hroot hgeo longest J hJ rho T hT hext hgen q hq *
      reflectionElement C hBN hroot hgeo longest J hJ rho T hT hext hgen q hq = 1 := by
  apply Subtype.ext
  change chosenWeyl C hBN hroot hgeo longest J rho q hq *
    chosenWeyl C hBN hroot hgeo longest J rho q hq = 1
  simpa only [pow_two] using (chosen_spec C hBN hroot hgeo longest J rho q hq).1

theorem length_mul_reflection_lt_of_negative (w : H) (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho)
    (hp : q ∈ positiveRelativeGamma C hgeo longest J rho)
    (hn : A w q ∉ positiveRelativeGamma C hgeo longest J rho) :
    length s hs (w * reflectionElement C hBN hroot hgeo longest J hJ rho T hT hext hgen q hq) <
      length s hs w := by
  obtain ⟨word, hw, hlen⟩ := exists_reduced s hs w
  have hnword : (word.map (fun i : T => action C hBN hroot hgeo longest J rho i
      (hT i i.property))).prod q ∉ positiveRelativeGamma C hgeo longest J rho := by
    rw [← actionHom_word, hw]
    exact hn
  obtain ⟨j, hj, he⟩ := CarterGammaWordDeletionR17.erase_of_negative
    C hBN hroot hgeo longest J hJ rho T hT hext word q hq hp hnword
  have hpw : wordProd s word = (w : D.W) := congrArg Subtype.val hw
  have herase : wordElement s (word.eraseIdx j) =
      w * reflectionElement C hBN hroot hgeo longest J hJ rho T hT hext hgen q hq := by
    apply Subtype.ext
    change wordProd s (word.eraseIdx j) = (w : D.W) *
      chosenWeyl C hBN hroot hgeo longest J rho q hq
    change wordProd s (word.eraseIdx j) = wordProd s word *
      chosenWeyl C hBN hroot hgeo longest J rho q hq at he
    rwa [hpw] at he
  have hbound := length_word_le s hs (word.eraseIdx j)
  rw [herase] at hbound
  have heqlen := List.length_eraseIdx_add_one hj
  omega

theorem negative_iff_length_mul_reflection_lt (w : H) (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho)
    (hp : q ∈ positiveRelativeGamma C hgeo longest J rho) :
    A w q ∉ positiveRelativeGamma C hgeo longest J rho ↔
      length s hs (w * reflectionElement C hBN hroot hgeo longest J hJ rho T hT hext hgen q hq) <
        length s hs w := by
  constructor
  · exact length_mul_reflection_lt_of_negative C hBN hroot hgeo longest J hJ rho T hT hext hgen w q hq hp
  · intro hlt hpos
    let r := reflectionElement C hBN hroot hgeo longest J hJ rho T hT hext hgen q hq
    have hm : A w q ∈ relativeGamma C hgeo longest J rho := by
      rw [← actionHom_image C hBN hroot hgeo longest J rho T hT w]
      exact ⟨q, hq, rfl⟩
    have hn : A (w * r) q ∉ positiveRelativeGamma C hgeo longest J rho := by
      rw [map_mul]
      change A w (A r q) ∉ positiveRelativeGamma C hgeo longest J rho
      change A w (action C hBN hroot hgeo longest J rho q hq q) ∉
        positiveRelativeGamma C hgeo longest J rho
      rw [action_neg, map_neg]
      intro hneg
      exact CarterGammaPositivePartitionR16.not_both_positive
        C hBN hroot hgeo longest J hJ rho (A w q) hm ⟨hpos, hneg⟩
    have hback := length_mul_reflection_lt_of_negative
      C hBN hroot hgeo longest J hJ rho T hT hext hgen (w * r) q hq hp hn
    have hsq : r * r = 1 := reflectionElement_square C hBN hroot hgeo longest J hJ rho T hT hext hgen q hq
    change length s hs ((w * r) * r) < length s hs (w * r) at hback
    rw [mul_assoc, hsq, mul_one] at hback
    exact Nat.lt_asymm hlt hback

end Feit.CarterGammaLengthSignR17
