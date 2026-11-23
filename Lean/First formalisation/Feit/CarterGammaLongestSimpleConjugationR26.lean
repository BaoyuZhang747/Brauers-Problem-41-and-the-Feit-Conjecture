import Feit.CarterOppositionGammaFactorR24
import Feit.CarterSimpleRayPermutationR17

/-! A maximal element of the SAME original relative Coxeter subgroup is an
involution and conjugates each simple reflection to another simple reflection.
The positive quotient action is derived by negating its reversing action. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaLongestSimpleConjugationR26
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
local notation "A" => actionHom C hBN hroot hgeo longest J rho T hT
local notation "S" => positiveRelativeGamma C hgeo longest J rho

theorem maximal_neg_action_positive (w : H)
    (hmax : ∀ v : H, (cs).length v ≤ (cs).length w) :
    Set.MapsTo ((A w).trans (LinearEquiv.neg ℚ)) S S := by
  intro q hq
  have hrootq : q ∈ relativeGamma C hgeo longest J rho := by
    obtain ⟨a, ha, rfl⟩ := hq
    exact ⟨a, ha.1, rfl⟩
  have hm : ∀ v : H, length s hs v ≤ length s hs w := by
    intro v
    simpa only [system_length] using hmax v
  have hn := CarterOppositionGammaFactorR24.maximal_reverses
    C hBN hroot hgeo longest J hJ rho T hT hext hgen w hm q hrootq hq
  have hmem : A w q ∈ relativeGamma C hgeo longest J rho := by
    rw [← actionHom_image C hBN hroot hgeo longest J rho T hT w]
    exact ⟨q, hrootq, rfl⟩
  exact (CarterGammaPositivePartitionR16.neg_mem_positive_iff
    C hBN hroot hgeo longest J hJ rho (A w q) hmem).mpr hn

theorem maximal_square (w : H)
    (hmax : ∀ v : H, (cs).length v ≤ (cs).length w) : w * w = 1 := by
  let e := (A w).trans (LinearEquiv.neg ℚ)
  have he : Set.MapsTo e S S := maximal_neg_action_positive
    C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen w hmax
  by_contra hn
  obtain ⟨i, hi⟩ := (cs).exists_rightDescent_of_ne_one hn
  have hp := he (he (hext i i.property).1)
  have hvalue : e (e (i : X ⧸ C.rootSpan J)) = A (w * w) i := by
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.neg_apply, map_neg, neg_neg,
      map_mul, LinearEquiv.mul_apply]
  rw [hvalue] at hp
  have href : (cs).simple i =
      reflectionElement C hBN hroot hgeo longest J hJ rho T hT hext hgen i
        (hT i i.property) := by
    rw [system_simple]
    rfl
  have hlt : length s hs ((w * w) *
      reflectionElement C hBN hroot hgeo longest J hJ rho T hT hext hgen i
        (hT i i.property)) < length s hs (w * w) := by
    simpa only [CoxeterSystem.IsRightDescent, system_length, href] using hi
  exact ((negative_iff_length_mul_reflection_lt
    C hBN hroot hgeo longest J hJ rho T hT hext hgen (w * w) i
      (hT i i.property) (hext i i.property).1).mpr hlt) hp

theorem maximal_simple_conjugate (w : H)
    (hmax : ∀ v : H, (cs).length v ≤ (cs).length w) (i : T) :
    ∃ j : T, w * (cs).simple i = (cs).simple j * w ∧
      w * (cs).simple j = (cs).simple i * w := by
  let e := (A w).trans (LinearEquiv.neg ℚ)
  have he : Set.MapsTo e S S := maximal_neg_action_positive
    C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen w hmax
  have himage : e '' S = S := by
    apply PositiveExtremeEquivR17.image_eq_of_mapsTo e _ _ he
    exact (Set.toFinite {a | a ∈ Gamma C hgeo longest J rho ∧ b.IsPos a}).image
      (relativeRoot C J)
  have hi := PositiveExtremeEquivR17.extreme_map e himage (hext i i.property)
  obtain ⟨f, hf⟩ := CarterGammaExtremeRayR17.exists_positive_functional
    C hgeo longest J hJ rho
  obtain ⟨q, hq, c, hc, hqi⟩ :=
    FiniteExtremeRayExhaustionR17.exists_generator_positive_ray
      (fun q hq => (hext q hq).1) hi (hgen _ hi.1) f hf
  let j : T := ⟨q, hq⟩
  have hvalue : A w (i : X ⧸ C.rootSpan J) = (-c) • (j : X ⧸ C.rootSpan J) := by
    have hh := congrArg Neg.neg hqi
    simpa only [e, LinearEquiv.trans_apply, LinearEquiv.neg_apply, neg_neg, neg_smul]
      using hh
  obtain ⟨word, hw⟩ := exists_word s hs w
  let act := CarterGammaWordDeletionR17.simpleAction C hBN hroot hgeo longest J rho T hT
  let reflection := fun r : {q // q ∈ relativeGamma C hgeo longest J rho} =>
    chosenWeyl C hBN hroot hgeo longest J rho r r.property
  have hcj : ∀ j r, reflection (act j r) = s j * reflection r * (s j)⁻¹ := by
    intro j r
    exact chosenWeyl_conjugate C hBN hroot hgeo longest J hJ rho r r.property
      (s j) (chosen_pair C hBN hroot hgeo longest J rho j (hT j j.property))
  let r := (word.map act).prod ⟨i, hT i i.property⟩
  have hrval : r.val = A w (i : X ⧸ C.rootSpan J) := by
    change (((word.map (CarterGammaWordDeletionR17.simpleAction
      C hBN hroot hgeo longest J rho T hT)).prod ⟨i, hT i i.property⟩).val) = _
    rw [CarterGammaWordDeletionR17.word_action_val, ← actionHom_word, hw]
  have hspan : Submodule.span ℚ {r.val} = Submodule.span ℚ {(j : X ⧸ C.rootSpan J)} := by
    rw [hrval, hvalue]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hc.ne')) (j : X ⧸ C.rootSpan J)
  have hsame := chosenWeyl_eq_of_span_eq C hBN hroot hgeo longest J hJ rho
    r.val j r.property (hT j j.property) hspan
  have hcov := CarterGammaWordDeletionR17.Word.reflection_word s act reflection hcj word
    ⟨i, hT i i.property⟩
  change reflection r = wordProd s word * s i * (wordProd s word)⁻¹ at hcov
  have hwval : wordProd s word = (w : D.W) := congrArg Subtype.val hw
  rw [hwval] at hcov
  have hconj : w * (cs).simple i * w⁻¹ = (cs).simple j := by
    simp only [system_simple]
    apply Subtype.ext
    exact hcov.symm.trans hsame
  have hij : w * (cs).simple i = (cs).simple j * w := by
    have hh := congrArg (fun x : H => x * w) hconj
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hh
  have hsq := maximal_square C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen w hmax
  refine ⟨j, hij, ?_⟩
  calc
    w * (cs).simple j = w * (cs).simple j * (w * w) := by rw [hsq, mul_one]
    _ = w * ((cs).simple j * w) * w := by simp only [mul_assoc]
    _ = w * (w * (cs).simple i) * w := by rw [← hij]
    _ = (cs).simple i * w := by rw [← mul_assoc, hsq, one_mul]

end Feit.CarterGammaLongestSimpleConjugationR26
