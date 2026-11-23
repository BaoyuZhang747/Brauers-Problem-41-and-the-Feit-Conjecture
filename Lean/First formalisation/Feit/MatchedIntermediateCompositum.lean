import Feit.MatchedIntermediateCliffordTensorPair
import Feit.MatchedIntermediateCharacters
import Feit.MatchedIntermediatePrescribedRecovery

/-!
# The same fixed matched character correspondence at every intermediate group

The maps use literal restrictions of the original associated projective pair.
Their exact images receive the tensor field and normalized centralizer
properties; prescribed parameters are recovered from explicit published
realization input rather than supplied as an all-character hypothesis.
-/

noncomputable section
namespace Feit.MatchedIntermediateCompositum

open Feit.MatchedPullbackData Feit.ProjectiveCochains
open Feit.MatchedIntermediateClifford Feit.MatchedIntermediateCliffordTensorPair

universe u
variable {Ω V : Type u} [Group Ω] [Finite Ω] [Group V] [Finite V]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : ConjugationCompatible e c) (J : Subgroup V) (hNJ : N' ≤ J)

local notation "U" => lowerSubgroup P c
local notation "UJ" => (J ⊓ U : Subgroup V)

/-- The field and full normalized values belong to the actual image under
the fixed-pair Clifford bijection at J. -/
theorem characterEquiv_properties_of_coefficient
    (χ : UpperCharacters (theta := theta) e J hNJ)
    {b : ℕ} (B : J ⧸ N'.subgroupOf J → (Matrix (Fin b) (Fin b) cyclotomicClosure)ˣ)
    (hB : HasMatrixFactor (fun q r => (MatchedIntermediateCharacters.factor P e c hc J q r)⁻¹)
      (fun q => (B q : Matrix (Fin b) (Fin b) cyclotomicClosure)))
    (hirr : MatchedIntermediateCharacters.ParameterIrreducible J B)
    (hχ : (χ.val : J → ℂ) =
      (MatchedIntermediateCharacters.upperRepresentation P e c hc J B hB).character) :
    (characterEquiv P e c hc J hNJ χ).val.field = P.alpha.field ⊔ χ.val.field ∧
      ∀ v : UJ, (v : V) ∈ Subgroup.centralizer (N' : Set V) →
        χ.val ⟨(v : V), v.property.1⟩ / χ.val 1 =
          (characterEquiv P e c hc J hNJ χ).val v /
            (characterEquiv P e c hc J hNJ χ).val 1 := by
  have heq : upperParameterCharacter P e c hc J hNJ
      (coefficientRealization P e c hc J hNJ B hB hirr) = χ := by
    apply IrrAbove.ext
    intro v
    exact (congrFun (upperParameterCharacter_coefficient P e c hc J hNJ B hB hirr) v).trans
      (congrFun hχ v).symm
  have hψ : ((characterEquiv P e c hc J hNJ χ).val : UJ → ℂ) =
      (MatchedIntermediateCharacters.lowerRepresentation P e c hc J B hB).character := by
    rw [← heq]
    exact characterEquiv_coefficient P e c hc J hNJ B hB hirr
  have hupper := (MatchedIntermediateCharacters.upperCharacter_affords P e c hc J hNJ B hB hirr).trans hχ.symm
  have hlower := (MatchedIntermediateCharacters.lowerCharacter_affords P e c hc J hNJ B hB hirr).trans hψ.symm
  constructor
  · rw [χ.val.field_eq_of_realization _ hupper,
      (characterEquiv P e c hc J hNJ χ).val.field_eq_of_realization _ hlower]
    exact MatchedIntermediateCharacters.field_compositum P e c hc J hNJ B hB hirr
  · intro v hv
    have ht := MatchedIntermediateCharacters.normalized_centralizer P e c hc J hNJ B hB hirr v hv
    rw [hupper, hlower] at ht
    exact ht

/-- The explicit published realization input constructs a parameter for each
prescribed character, so the properties hold for its exact bijection image. -/
theorem characterEquiv_properties (h : BrauerRealisationInput J)
    (χ : UpperCharacters (theta := theta) e J hNJ) :
    (characterEquiv P e c hc J hNJ χ).val.field = P.alpha.field ⊔ χ.val.field ∧
      ∀ v : UJ, (v : V) ∈ Subgroup.centralizer (N' : Set V) →
        χ.val ⟨(v : V), v.property.1⟩ / χ.val 1 =
          (characterEquiv P e c hc J hNJ χ).val v /
            (characterEquiv P e c hc J hNJ χ).val 1 := by
  have hAbove : Irr.LiesAbove (N'.subgroupOf J).subtype
      (Irr.ofOrdinary (upperCharacter (theta := theta) e J hNJ))
      (Irr.ofOrdinary χ.val.realization) := by
    simpa only [Irr.ofOrdinary_realization] using χ.property
  obtain ⟨b, B, hB, hirr, hχ⟩ :=
    MatchedIntermediatePrescribedRecovery.exists_parameter_for_character P e c hc J hNJ h
      χ.val.realization hAbove
  exact characterEquiv_properties_of_coefficient P e c hc J hNJ χ B hB hirr
    (hχ.trans χ.val.realization_character).symm

/-- The source's complete centralizer intersection is contained in the lower
group; no centralizing element is omitted from the normalized equality. -/
theorem characterEquiv_normalized_centralizer (h : BrauerRealisationInput J)
    (χ : UpperCharacters (theta := theta) e J hNJ)
    (v : (Subgroup.centralizer (N' : Set V) ⊓ J : Subgroup V)) :
    χ.val ⟨(v : V), v.property.2⟩ / χ.val 1 =
      (characterEquiv P e c hc J hNJ χ).val
        ⟨(v : V), v.property.2, centralizer_le_lower P e c hc v.property.1⟩ /
          (characterEquiv P e c hc J hNJ χ).val 1 :=
  (characterEquiv_properties P e c hc J hNJ h χ).2
    ⟨(v : V), v.property.2, centralizer_le_lower P e c hc v.property.1⟩ v.property.1

/-- At every J the prescribed character and its exact bijection image share
one recovered coefficient parameter for the original fixed projective pair. -/
theorem exists_coefficient_parameter (h : BrauerRealisationInput J)
    (χ : UpperCharacters (theta := theta) e J hNJ) :
    ∃ (b : ℕ) (B : J ⧸ N'.subgroupOf J → (Matrix (Fin b) (Fin b) cyclotomicClosure)ˣ)
      (hB : HasMatrixFactor (fun q r => (MatchedIntermediateCharacters.factor P e c hc J q r)⁻¹)
        (fun q => (B q : Matrix (Fin b) (Fin b) cyclotomicClosure))),
      MatchedIntermediateCharacters.ParameterIrreducible J B ∧
      (χ.val : J → ℂ) =
        (MatchedIntermediateCharacters.upperRepresentation P e c hc J B hB).character ∧
      ((characterEquiv P e c hc J hNJ χ).val : UJ → ℂ) =
        (MatchedIntermediateCharacters.lowerRepresentation P e c hc J B hB).character := by
  have hAbove : Irr.LiesAbove (N'.subgroupOf J).subtype
      (Irr.ofOrdinary (upperCharacter (theta := theta) e J hNJ))
      (Irr.ofOrdinary χ.val.realization) := by
    simpa only [Irr.ofOrdinary_realization] using χ.property
  obtain ⟨b, B, hB, hirr, hχ⟩ :=
    MatchedIntermediatePrescribedRecovery.exists_parameter_for_character P e c hc J hNJ h
      χ.val.realization hAbove
  have htrace := hχ.trans χ.val.realization_character
  have heq : upperParameterCharacter P e c hc J hNJ
      (coefficientRealization P e c hc J hNJ B hB hirr) = χ := by
    apply IrrAbove.ext
    intro v
    exact congrFun ((upperParameterCharacter_coefficient P e c hc J hNJ B hB hirr).trans htrace) v
  refine ⟨b, B, hB, hirr, htrace.symm, ?_⟩
  rw [← heq]
  exact characterEquiv_coefficient P e c hc J hNJ B hB hirr

/-- A family of genuine character bijections at all intermediate subgroups.
The displayed equality fixes the family to the same original matrix pair,
whose parameter computation is proved in MatchedIntermediateCliffordTensorPair.
Brauer realization remains a visible published background input. -/
theorem exists_family_of_character_bijections
    (h : ∀ (J : Subgroup V), N' ≤ J → BrauerRealisationInput J) :
    ∃ F : ∀ (J : Subgroup V) (hNJ : N' ≤ J),
        UpperCharacters (theta := theta) e J hNJ ≃ LowerCharacters P e c hc J hNJ,
      (∀ J hNJ, F J hNJ = characterEquiv P e c hc J hNJ) ∧
      ∀ (J : Subgroup V) (hNJ : N' ≤ J),
        (J ⊓ U : Subgroup V) < J ∧
        (J ⊓ U : Subgroup V).relIndex J = (N ⊓ H).relIndex N ∧
        1 < (J ⊓ U : Subgroup V).relIndex J ∧
        ∀ χ, (F J hNJ χ).val.field = P.alpha.field ⊔ χ.val.field ∧
          ∀ v : (Subgroup.centralizer (N' : Set V) ⊓ J : Subgroup V),
            χ.val ⟨(v : V), v.property.2⟩ / χ.val 1 =
              (F J hNJ χ).val
                ⟨(v : V), v.property.2, centralizer_le_lower P e c hc v.property.1⟩ /
                  (F J hNJ χ).val 1 := by
  refine ⟨fun J hNJ => characterEquiv P e c hc J hNJ, fun _ _ => rfl, ?_⟩
  intro J hNJ
  refine ⟨intermediate_lower_proper P e c hc J hNJ,
    intermediate_index P e c hc J hNJ, intermediate_index_gt_one P e c hc J hNJ, ?_⟩
  intro χ
  exact ⟨(characterEquiv_properties P e c hc J hNJ (h J hNJ) χ).1,
    characterEquiv_normalized_centralizer P e c hc J hNJ (h J hNJ) χ⟩

end Feit.MatchedIntermediateCompositum
