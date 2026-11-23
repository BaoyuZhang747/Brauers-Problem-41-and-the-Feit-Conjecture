import Feit.CarterGammaCoxeterWordsR18
import Feit.CarterGammaLengthSignR17
import Feit.MathlibCoxeterInversionR24
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

/-! A longest word in the original relative reflection subgroup enumerates
all its reflections exactly once. The same word gives every class-weight sum;
neither an inversion enumeration nor a deformation multiplicity is supplied. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterGammaLongestReflectionEnumerationR24

theorem sum_rightInvSeq {B W A : Type*} [Group W] [AddCommMonoid A]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (f : W → A)
    (hf : ∀ w t, f (w * t * w⁻¹) = f t) (word : List B) :
    ((cs.rightInvSeq word).map f).sum = (word.map (fun i => f (cs.simple i))).sum := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    simp only [CoxeterSystem.rightInvSeq, List.map_cons, List.sum_cons]
    have hc := hf (cs.wordProd word)⁻¹ (cs.simple i)
    simp only [inv_inv] at hc
    rw [hc, ih]

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaWeylCovarianceR17
open CarterGammaWordMinimumR17 CarterGammaWordActionR17 CarterGammaLengthSignR17
open CarterGammaCoxeterSystemR18 CarterGammaCoxeterWordsR18
open InvolutionWordLengthR17 FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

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
local notation "H" => generated (simple C hBN hroot hgeo longest J rho T hT)
local notation "cs" => system C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
local notation "R" => reflectionElement C hBN hroot hgeo longest J hJ rho T hT hext hgen

local instance generatedFintype :
    Fintype (generated (simple C hBN hroot hgeo longest J rho T hT)) := Fintype.ofFinite _

theorem exists_positive_reflection (t : H) (ht : (cs).IsReflection t) :
    ∃ (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J rho),
      q ∈ positiveRelativeGamma C hgeo longest J rho ∧ t = R q hq := by
  obtain ⟨w, i, rfl⟩ := ht
  obtain ⟨word, hw⟩ := exists_word s hs w
  let act := CarterGammaWordDeletionR17.simpleAction C hBN hroot hgeo longest J rho T hT
  let reflection := fun r : {q // q ∈ relativeGamma C hgeo longest J rho} =>
    chosenWeyl C hBN hroot hgeo longest J rho r r.property
  have hc : ∀ j r, reflection (act j r) = s j * reflection r * (s j)⁻¹ := by
    intro j r
    exact chosenWeyl_conjugate C hBN hroot hgeo longest J hJ rho r r.property
      (s j) (chosen_pair C hBN hroot hgeo longest J rho j (hT j j.property))
  let r := (word.map act).prod ⟨i, hT i i.property⟩
  have he := CarterGammaWordDeletionR17.Word.reflection_word s act reflection hc word
    ⟨i, hT i i.property⟩
  change reflection r = wordProd s word * s i * (wordProd s word)⁻¹ at he
  have hwval : wordProd s word = (w : D.W) := congrArg Subtype.val hw
  rw [hwval] at he
  have hr : R r.val r.property = w * (cs).simple i * w⁻¹ := by
    apply Subtype.ext
    rw [system_simple C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen]
    exact he
  obtain hp | hn := CarterGammaPositivePartitionR16.positive_or_negative
    C hBN hroot hgeo longest J hJ rho r.val r.property
  · exact ⟨r.val, r.property, hp, hr.symm⟩
  · have hneg := CarterGammaReflectionClosureR16.neg_mem
      C hBN hroot hgeo longest J rho r.val r.property
    have heq : R r.val r.property = R (-r.val) hneg := by
      apply Subtype.ext
      apply chosenWeyl_eq_of_span_eq C hBN hroot hgeo longest J hJ rho
        r.val (-r.val) r.property hneg
      rw [show -r.val = (-1 : ℚ) • r.val by simp,
        Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num : (-1 : ℚ) ≠ 0))]
    exact ⟨-r.val, hneg, hn, hr.symm.trans heq⟩

theorem reflection_mem_rightInvSeq_of_descent (word : List T)
    (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J rho)
    (hp : q ∈ positiveRelativeGamma C hgeo longest J rho)
    (hlt : (cs).length ((cs).wordProd word * R q hq) < (cs).length ((cs).wordProd word)) :
    R q hq ∈ (cs).rightInvSeq word := by
  have hn : actionHom C hBN hroot hgeo longest J rho T hT (wordElement s word) q ∉
      positiveRelativeGamma C hgeo longest J rho := by
    apply (negative_iff_length_mul_reflection_lt
      C hBN hroot hgeo longest J hJ rho T hT hext hgen (wordElement s word) q hq hp).mpr
    simpa only [system_wordProd, system_length] using hlt
  have hnword : (word.map (fun i : T => action C hBN hroot hgeo longest J rho i
      (hT i i.property))).prod q ∉ positiveRelativeGamma C hgeo longest J rho := by
    rw [← actionHom_word]
    exact hn
  obtain ⟨j, hj, he⟩ := CarterGammaWordDeletionR17.erase_of_negative
    C hBN hroot hgeo longest J hJ rho T hT hext word q hq hp hnword
  have heH : (cs).wordProd (word.eraseIdx j) = (cs).wordProd word * R q hq := by
    rw [system_wordProd, system_wordProd]
    apply Subtype.ext
    exact he
  have hget : ((cs).rightInvSeq word).getD j 1 = R q hq := by
    apply mul_left_cancel (a := (cs).wordProd word)
    exact ((cs).wordProd_mul_getD_rightInvSeq word j).trans heH
  have hj' : j < ((cs).rightInvSeq word).length := by
    simpa only [CoxeterSystem.length_rightInvSeq] using hj
  exact List.mem_iff_getElem.mpr
    ⟨j, hj', (List.getD_eq_getElem ((cs).rightInvSeq word) 1 hj').symm.trans hget⟩

theorem mem_rightInvSeq_iff_of_maximal (word : List T)
    (hmax : ∀ w : H, (cs).length w ≤ (cs).length ((cs).wordProd word)) (t : H) :
    t ∈ (cs).rightInvSeq word ↔ (cs).IsReflection t := by
  constructor
  · exact (cs).isReflection_of_mem_rightInvSeq word
  · intro ht
    have hle := hmax ((cs).wordProd word * t)
    have hne := ht.length_mul_left_ne ((cs).wordProd word)
    have hlt : (cs).length ((cs).wordProd word * t) < (cs).length ((cs).wordProd word) := by
      omega
    obtain ⟨q, hq, hp, rfl⟩ := exists_positive_reflection
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen t ht
    exact reflection_mem_rightInvSeq_of_descent
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen word q hq hp hlt

theorem exists_longest_reflection_word : ∃ word : List T,
    (cs).IsReduced word ∧
      (∀ w : H, (cs).length w ≤ word.length) ∧
      ((cs).rightInvSeq word).Nodup ∧
      (∀ t : H, t ∈ (cs).rightInvSeq word ↔ (cs).IsReflection t) := by
  obtain ⟨w, _, hmax⟩ := Finset.univ.exists_max_image (fun w : H => (cs).length w)
    (Finset.univ_nonempty : (Finset.univ : Finset H).Nonempty)
  obtain ⟨word, hred, hw⟩ := (cs).exists_isReduced w
  have hm : ∀ v : H, (cs).length v ≤ (cs).length ((cs).wordProd word) := by
    intro v
    rw [← hw]
    exact hmax v (Finset.mem_univ v)
  refine ⟨word, hred, ?_, hred.nodup_rightInvSeq, ?_⟩
  · intro v
    rw [← hred.eq]
    exact hm v
  · exact mem_rightInvSeq_iff_of_maximal
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen word hm

theorem exists_longest_word_class_sums {A : Type*} [AddCommMonoid A] :
    ∃ word : List T, (cs).IsReduced word ∧
      (∀ w : H, (cs).length w ≤ word.length) ∧
      ∀ (f : H → A), (∀ w t, f (w * t * w⁻¹) = f t) →
        (∑ t ∈ (Finset.univ.filter (cs).IsReflection), f t) =
          (word.map (fun i => f ((cs).simple i))).sum := by
  obtain ⟨word, hred, hmax, hnodup, hmem⟩ := exists_longest_reflection_word
    C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
  refine ⟨word, hred, hmax, ?_⟩
  intro f hf
  have hset : Finset.univ.filter (cs).IsReflection = ((cs).rightInvSeq word).toFinset := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    exact (hmem t).symm
  rw [hset, List.sum_toFinset f hnodup]
  exact sum_rightInvSeq (cs) f hf word

end Feit.CarterGammaLongestReflectionEnumerationR24
