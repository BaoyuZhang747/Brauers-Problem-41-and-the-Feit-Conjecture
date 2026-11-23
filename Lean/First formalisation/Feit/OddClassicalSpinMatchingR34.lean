import Feit.CentralInflationTransportR34
import Feit.G2OriginalOddMatchedPairR28

/-! The final matching adapter for the original classical Spin group.
The lower group may contain a square torus. Its line is used without a
faithfulness or cyclicity assumption, and the same A/D quotient return is
composed through A/Omega before the existing central inflation theorem. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddClassicalSpinMatchingR34
open G2OriginalOddMatchedPairR28 CentralInflationTransportR34
open CentralInflationGeometryR11 CentralInflationSupplementR11
universe u
variable {G N : Type u} [Group G] [Finite G] [Group N] [Finite N]

theorem linear_restriction_irreducible (S U : Subgroup G) (Y : U →* ℂˣ) :
    Representation.IsIrreducible ((linearIrr Y).realization.representation.comp
      (Subgroup.inclusion (inf_le_right : S ⊓ U ≤ U))) := by
  let beta := OrdinaryIrreducibleCharacter.ofLinearCharacter
    (Y.comp (Subgroup.inclusion (inf_le_right : S ⊓ U ≤ U)))
  letI : Representation.IsIrreducible beta.representation := beta.irreducible
  apply MatchedTensorNormal.isIrreducible_of_character_eq beta.representation
  funext l
  change beta.character l = (linearIrr Y).realization.character ⟨l, l.property.2⟩
  rw [Irr.realization_character, linearIrr_value]
  exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ _

theorem linear_restriction_field (S U : Subgroup G) (Y : U →* ℂˣ)
    (hfield : characterField (fun l : ↥(U ⊓ S) => (Y ⟨l, l.property.1⟩ : ℂ)) =
      cyclotomicField 4) :
    (originalLower S U (linearIrr Y) (linear_restriction_irreducible S U Y)).field =
      cyclotomicField 4 := by
  let e : ↥(S ⊓ U) ≃* ↥(U ⊓ S) := MulEquiv.subgroupCongr (inf_comm S U)
  have hv : (originalLower S U (linearIrr Y)
      (linear_restriction_irreducible S U Y)).character =
      (fun l : ↥(U ⊓ S) => (Y ⟨l, l.property.1⟩ : ℂ)) ∘ e := by
    funext l
    change (linearIrr Y).realization.character ⟨l, l.property.2⟩ = _
    rw [Irr.realization_character, linearIrr_value]
    rfl
  change characterField _ = _
  rw [hv, characterField_comp_eq_of_surjective _ _ e.surjective]
  exact hfield

/-- Internal final join: all lower and return premises come from native constructors. -/
theorem exists_original_pair
    (S Dbar U : Subgroup G) [S.Normal] [Dbar.Normal] (hSD : S ≤ Dbar)
    (B : Subgroup (MulAut N)) (hB : ∀ n : N, MulAut.conj n ∈ B)
    (e : G ≃* B) (hS : S.map e.toMonoidHom = innerSubgroup B hB)
    (X : Irr G) (hX : Representation.IsIrreducible
      (X.realization.representation.comp S.subtype))
    (Y : U →* ℂˣ) (hsup : S ⊔ U = ⊤) (hproper : U ⊓ S < S)
    (hfield : characterField (fun l : ↥(U ⊓ S) => (Y ⟨l, l.property.1⟩ : ℂ)) =
      cyclotomicField 4)
    (hG : BrauerRealisationInput G) (hU : BrauerRealisationInput U)
    (hBB : BrauerRealisationInput B)
    (hBU : BrauerRealisationInput (transportedLower B e U))
    (hreturn : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (cyclotomicField 4) tau →
      ∃ ell : G ⧸ Dbar →* ℂˣ,
        Irr.galoisConjugate hG tau X = X.twist (ell.comp (QuotientGroup.mk' Dbar)) ∧
        LinearCharacterGalois.coefficient tau Y =
          (ell.comp ((QuotientGroup.mk' Dbar).comp U.subtype)) * Y)
    (chi : OrdinaryIrreducibleCharacter N)
    (hchi : ∀ n : N, X (e.symm (innerMap B hB n)) = chi.character n) :
    ∃ P : CyclotomicMatchedPairRealization N chi B,
      P.pair.alpha.field = cyclotomicField 4 ∧ P.pair.alpha.degree = 1 := by
  let q : G ⧸ S →* G ⧸ Dbar := QuotientGroup.lift S (QuotientGroup.mk' Dbar) (by
    intro g hg
    exact (QuotientGroup.eq_one_iff _).mpr (hSD hg))
  have hq : q.comp (QuotientGroup.mk' S) = QuotientGroup.mk' Dbar := by
    ext g
    rfl
  have hf := linear_restriction_field S U Y hfield
  have hr : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure
        (originalLower S U (linearIrr Y) (linear_restriction_irreducible S U Y)).field tau →
      ∃ ell : G ⧸ S →* ℂˣ,
        Irr.galoisConjugate hG tau X = X.twist (ell.comp (QuotientGroup.mk' S)) ∧
        Irr.galoisConjugate hU tau (linearIrr Y) =
          (linearIrr Y).twist (ell.comp ((QuotientGroup.mk' S).comp U.subtype)) := by
    intro tau hfix
    rw [hf] at hfix
    obtain ⟨ell, hx, hy⟩ := hreturn tau hfix
    refine ⟨ell.comp q, ?_, ?_⟩
    · simpa only [MonoidHom.comp_assoc, hq] using hx
    · have ht := linear_galois_twist Y
        (ell.comp ((QuotientGroup.mk' Dbar).comp U.subtype)) hU tau hy
      simpa only [MonoidHom.comp_assoc, ← hq] using ht
  obtain ⟨P, hPf, hPd⟩ := exists_original_realization B hB e S U hS X (linearIrr Y)
    hX (linear_restriction_irreducible S U Y) hG hU hBB hBU hsup
    (by simpa only [inf_comm] using hproper) hr chi hchi
  refine ⟨P, hPf.trans hf, hPd.trans ?_⟩
  exact Irr.degree_ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter Y)

end Feit.OddClassicalSpinMatchingR34
