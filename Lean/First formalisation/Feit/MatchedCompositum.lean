import Feit.MatchedCliffordTensorPair
import Feit.MatchedTensorCharacters
import Feit.MatchedPullbackIndices
import Feit.MatchedPrescribedRecovery

/-!
# Properties of the actual matched character bijection

The correspondence is the derived Clifford character equivalence. Its
coefficient-parameter computation attaches the proved field and centralizer
properties to that actual map. The explicit published Brauer realization
input is used only to construct a coefficient parameter for each prescribed
character; no all-character tensor presentation is postulated.
-/

noncomputable section
namespace Feit.MatchedCompositum

open Feit.MatchedPullbackData Feit.MatchedTensorSystems
open Feit.MatchedCliffordBijection Feit.MatchedCliffordTensorPair
open Feit.ProjectiveCochains

universe u
variable {Ω V : Type u} [Group Ω] [Finite Ω] [Group V] [Finite V]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : ConjugationCompatible e c)

local notation "U" => lowerSubgroup P c

include hc in
omit [Finite V] in
/-- The group conclusions use the literal inverse-image lower subgroup.
The normal-intersection equality is expressed through the specified normal
group isomorphism, so the two ambient groups are not silently identified. -/
theorem pullback_geometry :
    (∀ v : V, ∃ n : N', ∃ u : U, v = (n : V) * (u : V)) ∧
      (U).comap N'.subtype = H.comap (normalEmbed e) ∧
      Subgroup.centralizer (N' : Set V) ≤ U :=
  ⟨(data P e c hc).cover, lower_normal_preimage P e c hc,
    centralizer_le_lower P e c hc⟩

/-- Once a literal coefficient tensor affords the prescribed upper character,
the actual Clifford bijection has the proved field and normalized values. -/
theorem characterEquiv_properties_of_coefficient
    (χ : UpperCharacters (theta := theta) e)
    {b : ℕ} (B : V ⧸ N' → (Matrix (Fin b) (Fin b) cyclotomicClosure)ˣ)
    (hB : HasMatrixFactor (fun q r => (factor P e c hc q r)⁻¹)
      (fun q => (B q : Matrix (Fin b) (Fin b) cyclotomicClosure)))
    (hirr : MatchedTensorCharacters.ParameterIrreducible B)
    (hχ : (χ.val : V → ℂ) = (upperRepresentation P e c hc B hB).character) :
    (characterEquiv P e c hc χ).val.field = P.alpha.field ⊔ χ.val.field ∧
      ∀ v : U, (v : V) ∈ Subgroup.centralizer (N' : Set V) →
        χ.val (v : V) / χ.val 1 =
          (characterEquiv P e c hc χ).val v / (characterEquiv P e c hc χ).val 1 := by
  have heq : upperParameterCharacter P e c hc
      (coefficientRealization P e c hc B hB hirr) = χ := by
    apply IrrAbove.ext
    intro v
    exact (congrFun (upperParameterCharacter_coefficient P e c hc B hB hirr) v).trans
      (congrFun hχ v).symm
  have hψ : ((characterEquiv P e c hc χ).val : U → ℂ) =
      (lowerRepresentation P e c hc B hB).character := by
    rw [← heq]
    exact characterEquiv_coefficient P e c hc B hB hirr
  let : Nonempty (Fin b) := MatchedTensorCharacters.parameter_nonempty B hirr
  constructor
  · simpa only [Irr.realization_field] using
      field_compositum P e c hc B hB
        (MatchedTensorCharacters.upper_irreducible P e c hc B hB hirr)
        (MatchedTensorCharacters.lower_irreducible P e c hc B hB hirr)
        χ.val.realization (characterEquiv P e c hc χ).val.realization
        (χ.val.realization_character.trans hχ)
        ((characterEquiv P e c hc χ).val.realization_character.trans hψ)
  · intro v hv
    simpa only [Irr.realization_character] using
      normalized_centralizer_values P e c hc B hB
        χ.val.realization (characterEquiv P e c hc χ).val.realization
        (χ.val.realization_character.trans hχ)
        ((characterEquiv P e c hc χ).val.realization_character.trans hψ) v hv

/-- Every prescribed upper character receives the field and centralizer
properties through the actual bijection. The published splitting-field input
is explicit; coefficient realizations and parameters are constructed from it. -/
theorem characterEquiv_properties (h : BrauerRealisationInput V)
    (χ : UpperCharacters (theta := theta) e) :
    (characterEquiv P e c hc χ).val.field = P.alpha.field ⊔ χ.val.field ∧
      ∀ v : U, (v : V) ∈ Subgroup.centralizer (N' : Set V) →
        χ.val (v : V) / χ.val 1 =
          (characterEquiv P e c hc χ).val v / (characterEquiv P e c hc χ).val 1 := by
  have hAbove : Irr.LiesAbove N'.subtype (Irr.ofOrdinary (theta.pullbackOfEquiv e))
      (Irr.ofOrdinary χ.val.realization) := by
    simpa only [Irr.ofOrdinary_realization] using χ.property
  obtain ⟨b, B, hB, hirr, hχ⟩ :=
    MatchedPrescribedRecovery.exists_parameter_for_character P e c hc h
      χ.val.realization hAbove
  exact characterEquiv_properties_of_coefficient P e c hc χ B hB hirr
    (hχ.trans χ.val.realization_character).symm

include e hc in
omit [Finite V] in
/-- The exact source index, with the ambient group itself as intermediate group. -/
theorem lower_index : (U).index = (N ⊓ H).relIndex N := by
  simpa only [top_inf_eq, Subgroup.relIndex_top_right] using
    intermediate_index P e c hc ⊤ le_top

include e hc in
omit [Finite V] in
theorem lower_index_gt_one : 1 < (U).index := by
  simpa only [top_inf_eq, Subgroup.relIndex_top_right] using
    intermediate_index_gt_one P e c hc ⊤ le_top

/-- A common coefficient parameter for the prescribed character and its exact
image. This certificate also feeds subsequent induction and conjugation work. -/
theorem exists_coefficient_parameter (h : BrauerRealisationInput V)
    (χ : UpperCharacters (theta := theta) e) :
    ∃ (b : ℕ) (B : V ⧸ N' → (Matrix (Fin b) (Fin b) cyclotomicClosure)ˣ)
      (hB : HasMatrixFactor (fun q r => (factor P e c hc q r)⁻¹)
        (fun q => (B q : Matrix (Fin b) (Fin b) cyclotomicClosure))),
      MatchedTensorCharacters.ParameterIrreducible B ∧
      (χ.val : V → ℂ) = (upperRepresentation P e c hc B hB).character ∧
      ((characterEquiv P e c hc χ).val : U → ℂ) =
        (lowerRepresentation P e c hc B hB).character := by
  have hAbove : Irr.LiesAbove N'.subtype (Irr.ofOrdinary (theta.pullbackOfEquiv e))
      (Irr.ofOrdinary χ.val.realization) := by
    simpa only [Irr.ofOrdinary_realization] using χ.property
  obtain ⟨b, B, hB, hirr, hχ⟩ :=
    MatchedPrescribedRecovery.exists_parameter_for_character P e c hc h
      χ.val.realization hAbove
  have htrace := hχ.trans χ.val.realization_character
  have heq : upperParameterCharacter P e c hc
      (coefficientRealization P e c hc B hB hirr) = χ := by
    apply IrrAbove.ext
    intro v
    exact congrFun ((upperParameterCharacter_coefficient P e c hc B hB hirr).trans htrace) v
  refine ⟨b, B, hB, hirr, htrace.symm, ?_⟩
  rw [← heq]
  exact characterEquiv_coefficient P e c hc B hB hirr

/-- The whole-group compositum correspondence on the actual sets of ordinary
irreducible characters, with explicit published realization input. -/
theorem exists_character_bijection (h : BrauerRealisationInput V) :
    (U < ⊤) ∧ (U).index = (N ⊓ H).relIndex N ∧ 1 < (U).index ∧
    ∃ F : UpperCharacters (theta := theta) e ≃ LowerCharacters P e c hc,
      ∀ χ, (F χ).val.field = P.alpha.field ⊔ χ.val.field ∧
        ∀ v : Subgroup.centralizer (N' : Set V),
          χ.val (v : V) / χ.val 1 =
            (F χ).val ⟨(v : V), centralizer_le_lower P e c hc v.property⟩ / (F χ).val 1 := by
  refine ⟨lowerSubgroup_lt_top P e c hc, lower_index P e c hc,
    lower_index_gt_one P e c hc, characterEquiv P e c hc, ?_⟩
  intro χ
  obtain ⟨hf, hv⟩ := characterEquiv_properties P e c hc h χ
  exact ⟨hf, fun v => hv ⟨(v : V), centralizer_le_lower P e c hc v.property⟩ v.property⟩

end Feit.MatchedCompositum
