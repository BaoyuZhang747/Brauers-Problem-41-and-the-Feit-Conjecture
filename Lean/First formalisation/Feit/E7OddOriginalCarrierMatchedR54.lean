import Feit.E7OddSameCharactersMatchedR54
import Feit.E7OddTwelveCarrierR38

/-! Construct the original odd E7 lower carrier and its SAME line before
joining the already constructed upper character. The actual normalized
power and base-line data are retained internal original geometric inputs;
no lower character, lower field, properness, supplement, ratio, common
return or matched pair is assumed. The upper return is an internal output
of the retained original upper constructor, not a published family input. -/

noncomputable section
set_option Elab.async false
namespace Feit.E7OddOriginalCarrierMatchedR54
open CyclicNormCarrier G2OriginalOddMatchedPairR28 E7OddSameCharactersMatchedR54

variable {A : Type*} [Group A] [Finite A]

/-- Native original carrier-to-matched composition with the prescribed X,
the same alpha and an internally constructed Y on the literal carrier. -/
theorem exists_carrier_matched
    (D S L Delta : Subgroup A) [D.Normal] [S.Normal]
    [IsMulCommutative L] [IsMulCommutative Delta]
    (hLS : L ≤ S) (hSD : S ≤ D) (hDeltaD : Delta ≤ D)
    (hSDelta : S ⊔ Delta = D) (hnoncomm : ¬ IsMulCommutative S)
    (hc : ∀ l : L, ∀ d : Delta, Commute (l : A) (d : A))
    (hdisjoint : L ⊓ Delta = ⊥) (h phi : A)
    (hhL : h ∈ Subgroup.centralizer (L : Set A))
    (hhDelta : h ∈ Subgroup.normalizer (Delta : Set A))
    (hgen : Subgroup.zpowers (QuotientGroup.mk' D h) = ⊤)
    (hcoset : QuotientGroup.mk' S h = QuotientGroup.mk' S phi)
    (n : L) (hpower : h ^ period D h = (n : A))
    (lambda : L →* ℂˣ) (K : IntermediateField ℚ ℂ)
    (hlambda : characterField (fun l => (lambda l : ℂ)) = K)
    (alpha : cyclotomicClosureˣ)
    (halpha : (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ period D h = lambda n)
    (X : Irr A) (theta : OrdinaryIrreducibleCharacter S)
    (hXtheta : ∀ s : S, X (s : A) = theta.character s)
    (hA : BrauerRealisationInput A)
    (hH : BrauerRealisationInput (carrier (L ⊔ Delta) h))
    (hCentral : Subgroup.centralizer (S : Set A) = ⊥)
    (hUpper : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure K sigma → ∃ ellD : A ⧸ D →* ℂˣ,
        Irr.galoisConjugate hA sigma X = X.twist (ellD.comp (QuotientGroup.mk' D)) ∧
        ellD (QuotientGroup.mk' D phi) = CyclotomicKummerCocycle.complexRatio alpha sigma) :
    ∃ Y : carrier (L ⊔ Delta) h →* ℂˣ,
      ∃ P : CyclotomicMatchedPairData S (carrier (L ⊔ Delta) h) theta (conjugationImage S),
        (∀ l : L, Y (Subgroup.inclusion (le_sup_left.trans (le_carrier _ h)) l) = lambda l) ∧
        (∀ d : Delta, Y (Subgroup.inclusion (le_sup_right.trans (le_carrier _ h)) d) = 1) ∧
        Y (generator (L ⊔ Delta) h) = Units.map cyclotomicClosure.subtype.toMonoidHom alpha ∧
        P.alpha = lowerCharacter S (L ⊔ Delta) h Y ∧ P.alpha.field = K ∧
        P.upperDimension = X.realization.degree ∧ P.lowerDimension = 1 ∧
        HEq P.upper (hA.realise X.realization).representation ∧
        HEq P.lower (hH.realise (linearIrr Y).realization).representation := by
  let B := L ⊔ Delta
  let H := carrier B h
  obtain ⟨hProper, hSup, hHD, hHS, Y, hYL, hYD, hYh, hField, hRatio⟩ :=
    E7OddTwelveCarrierR38.exists_carrier D S L Delta hLS hSD hDeltaD hSDelta
      hnoncomm hc hdisjoint h hhL hhDelta hgen n hpower lambda K hlambda alpha halpha
  have hLowerField : (lowerCharacter S B h Y).field = K := by
    let swap : (S ⊓ H : Subgroup A) ≃* (H ⊓ S : Subgroup A) :=
      MulEquiv.subgroupCongr (inf_comm S H)
    have hv : (lowerCharacter S B h Y).character =
        (fun x : (H ⊓ S : Subgroup A) =>
          (Y (Subgroup.inclusion inf_le_left x) : ℂ)) ∘ swap := by
      funext x
      exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ x
    change characterField _ = _
    rw [hv, characterField_comp_eq_of_surjective _ _ swap.surjective]
    exact hField
  obtain ⟨P, hPalpha, hPdim, hPdim1, hPR, hPT⟩ :=
    matched_of_same_characters D S B hSD (sup_le (hLS.trans hSD) hDeltaD)
      h phi hcoset alpha Y hYh X theta hXtheta hA hH hSup hProper hCentral
      (by
        intro sigma hfix
        rw [hLowerField] at hfix
        exact hUpper sigma hfix)
      (by
        intro sigma hfix
        rw [hLowerField] at hfix
        exact (hRatio sigma hfix).1)
  exact ⟨Y, P, hYL, hYD, hYh, hPalpha, (by rw [hPalpha]; exact hLowerField),
    hPdim, hPdim1, hPR, hPT⟩

end Feit.E7OddOriginalCarrierMatchedR54
