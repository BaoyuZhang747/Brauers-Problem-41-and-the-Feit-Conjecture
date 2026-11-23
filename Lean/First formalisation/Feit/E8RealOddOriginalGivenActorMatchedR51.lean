import Feit.E8RealOddOriginalActorCharactersR51
import Feit.E8RealOddOriginalOddMatchedR50
import Feit.CyclotomicMatchedRealization

/-! Assemble the original real-odd pair on the literal preimage of the
prescribed odd outer subgroup. Quotient coordinates, invariance, equal
real fields and the exact action image are the preceding native outputs.
This consumer retains the original chi and M; its return-family premise
must be supplied by original_all_returns, not cited as a source theorem. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8RealOddOriginalGivenActorMatchedR51
open E8RealOddOriginalActorCoordinatesR50

variable {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
  (hnonabelian : ¬ IsMulCommutative S)
  (E0 : Subgroup (MulAut S ⧸ innerAutomorphisms S))
  (chi : OrdinaryIrreducibleCharacter S)
  (hE0 : E0 ≤ chi.automorphismStabilizer.map (outerAutomorphismMap S))
  (hodd : Odd (Nat.card E0))
  (M : Subgroup S) (hM : M < ⊤) (phi : MulAut S)
  (hstable : ∀ s, phi s ∈ M ↔ s ∈ M)
  (f : ℕ) (horder : orderOf (outerAutomorphismMap S phi) = f)
  (n : S) (hn : n ∈ M) (hpower : phi ^ f = MulAut.conj n)
  (hgen : Subgroup.zpowers (outerAutomorphismMap S phi) = ⊤)
  (lambda : OrdinaryIrreducibleCharacter M)
  (hreturns : ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (j : ℤ),
    (∀ g, sigma (chi.closureCharacter g) = chi.closureCharacter ((phi ^ j) g)) ↔
      ∀ x, sigma (lambda.closureCharacter x) = lambda.closureCharacter
        ((InductionTransport.subgroupEquiv phi M M hstable ^ j) x))
  (hreal : ∀ g, closureConjugation (chi.closureCharacter g) = chi.closureCharacter g)
  (hA : BrauerRealisationInput (actor E0))
  (hH : BrauerRealisationInput (lower M phi E0))

include hnonabelian hE0 hodd hM horder hn hpower hgen hreturns hreal hA hH in
theorem original_odd_matched_on_actor :
    ∃ P : CyclotomicMatchedPairData (normal E0) (lower M phi E0)
      (chi.pullbackOfEquiv (normalEquiv hnonabelian E0)) (conjugationImage (normal E0)),
      (∀ x : (normal E0 ⊓ lower M phi E0 : Subgroup (actor E0)),
        P.alpha.character x = lambda.character
          (lowerEquiv hnonabelian E0 M phi hstable f horder n hn hpower
            ((MackeyConsequences.intersectionEquiv (normal E0) (lower M phi E0)).symm x))) ∧
      P.alpha.field = chi.field := by
  let eA := CharacterExtensions.preimageQuotientEquiv (innerAutomorphisms S) E0
  let eH := E8RealOddOriginalAutGeometryR50.original_given_outer_quotient M phi hgen E0
  letI : IsCyclic (MulAut S ⧸ innerAutomorphisms S) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, hgen⟩
  letI : IsCyclic (actor E0 ⧸ normal E0) := eA.isCyclic.mpr inferInstance
  letI : IsCyclic (lower M phi E0 ⧸ (normal E0).subgroupOf (lower M phi E0)) :=
    eH.isCyclic.mpr inferInstance
  have hoddA : Odd (Nat.card (actor E0 ⧸ normal E0)) := by
    rwa [Nat.card_congr eA.toEquiv]
  have hoddH : Odd (Nat.card (lower M phi E0 ⧸ (normal E0).subgroupOf (lower M phi E0))) := by
    rwa [Nat.card_congr eH.toEquiv]
  obtain ⟨hf, hu, hl⟩ := E8RealOddOriginalActorCharactersR51.original_pulled_real_fields
    hnonabelian E0 chi M phi hstable f horder n hn hpower lambda hreturns hreal
  obtain ⟨P, htrace, hfield⟩ := E8RealOddOriginalOddMatchedR50.original_odd_matched
    (normal E0) (lower M phi E0)
    (chi.pullbackOfEquiv (normalEquiv hnonabelian E0))
    (lambda.pullbackOfEquiv (lowerEquiv hnonabelian E0 M phi hstable f horder n hn hpower))
    (E8RealOddOriginalAutGeometryR50.original_given_outer_geometry hnonabelian M hM phi
      hstable f horder n hn hpower hgen E0)
    (original_centralizer hnonabelian E0) hoddA hoddH hA hH
    (E8RealOddOriginalActorCharactersR51.original_upper_invariance hnonabelian E0 chi hE0)
    (E8RealOddOriginalActorCharactersR51.original_lower_invariance hnonabelian E0 chi hE0
      M phi hstable f horder n hn hpower lambda hreturns)
    hu hl hf
  refine ⟨P, htrace, ?_⟩
  exact hfield.trans (chi.pullback_field _ _)

include hnonabelian hE0 hodd hM horder hn hpower hgen hreturns hreal hA hH in
theorem original_given_actor_realization :
    ∃ R : CyclotomicMatchedPairRealization S chi (actor E0),
      R.pair.alpha.field = chi.field := by
  obtain ⟨P, _, hfield⟩ := original_odd_matched_on_actor hnonabelian E0 chi hE0 hodd
    M hM phi hstable f horder n hn hpower hgen lambda hreturns hreal hA hH
  let R := P.realizationOfUpperTrace chi (actor E0) (normalEquiv hnonabelian E0)
    (fun x => P.upper_affords x) (original_action_image hnonabelian E0)
  exact ⟨R, hfield⟩

set_option pp.maxSteps 20000 in
#check original_odd_matched_on_actor
set_option pp.maxSteps 20000 in
#check original_given_actor_realization
end Feit.E8RealOddOriginalGivenActorMatchedR51
