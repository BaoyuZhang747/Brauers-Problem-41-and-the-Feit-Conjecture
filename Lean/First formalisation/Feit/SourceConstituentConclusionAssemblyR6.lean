import Feit.SourceUniformConclusionR6
import Feit.SelectorRealizationCoordinatesR3
import Feit.FiniteAdditiveCharacterFieldR2

/-! Assembly of the existing literal constituent conclusion from an actual
matched realization and its exact lower beta trace. The alpha field is
derived by reindexing that trace; the original full stabilizer is identified
with the ordinary realization's stabilizer, retaining the same matrices.
The characteristic-two clause follows from Q(zeta_2)=Q. Concrete source
consumers must supply their established beta-field and constituent-compositum
identities. These are auxiliary hypotheses here, not literature inputs or
inhabitants of the still-open full source-family conclusion. -/

noncomputable section
namespace Feit.SourceConstituentConclusionAssemblyR6
open SelectorStabilizerGeometryR2

variable {N : Type} [Group N] (chi : Irr N)

theorem automorphisms_eq_realization_stabilizer :
    automorphisms chi = chi.realization.automorphismStabilizer := by
  ext a
  change Irr.automorphism a chi = chi ↔ ∀ n,
    chi.realization.character (a n) = chi.realization.character n
  rw [Irr.automorphism_eq_self_iff]
  simp only [← congrFun chi.realization_character]

theorem alpha_field_of_beta {M : Type} [Group M] (beta0 : Irr M)
    (P : CyclotomicMatchedPairRealization N chi.realization (automorphisms chi))
    (E : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient))
    (htrace : ∀ m, P.pair.alpha.character (E m) = beta0 m) :
    P.pair.alpha.field = beta0.field := by
  change characterField P.pair.alpha.character = characterField (beta0 : M → ℂ)
  rw [← characterField_comp_eq_of_surjective P.pair.alpha.character E E.surjective]
  exact congrArg characterField (funext htrace)

theorem of_fields (r p : ℕ)
    (P : CyclotomicMatchedPairRealization N chi.realization (automorphisms chi))
    (halpha : P.pair.alpha.field = cyclotomicField r ⊔ cyclotomicField p)
    (hjoin : chi.field ⊔ cyclotomicField p = cyclotomicField r ⊔ cyclotomicField p) :
    SourceUniformConclusionR6.ConstituentConclusion chi r p := by
  have hmap : (automorphisms chi).map (MulAut.congr (MulEquiv.refl N)).toMonoidHom =
      chi.realization.automorphismStabilizer := by
    change (automorphisms chi).map (MonoidHom.id _) = _
    rw [Subgroup.map_id, automorphisms_eq_realization_stabilizer]
  let Q := P.originalCoordinates (MulEquiv.refl N) chi.realization
    chi.realization.automorphismStabilizer (fun _ => rfl) hmap
  have hQ : Q.pair.alpha.field = P.pair.alpha.field := rfl
  refine ⟨Q, hQ.trans (halpha.trans hjoin.symm), hQ.trans halpha, ?_⟩
  intro hp
  have hc : chi.field = cyclotomicField r := by
    simpa only [hp, FiniteAdditiveCharacterFieldR2.cyclotomic_two, sup_bot_eq] using hjoin
  have ha : Q.pair.alpha.field = cyclotomicField r := by
    simpa only [hp, FiniteAdditiveCharacterFieldR2.cyclotomic_two, sup_bot_eq] using
      hQ.trans halpha
  exact ⟨hc, ha⟩

/-- Exact actual beta trace and its proved field identify the lower field of
the same matched cover. No alpha-field or characteristic-two premise is used. -/
theorem of_beta (r p : ℕ) {M : Type} [Group M] (beta0 : Irr M)
    (P : CyclotomicMatchedPairRealization N chi.realization (automorphisms chi))
    (E : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient))
    (htrace : ∀ m, P.pair.alpha.character (E m) = beta0 m)
    (hbeta : beta0.field = cyclotomicField r ⊔ cyclotomicField p)
    (hjoin : chi.field ⊔ cyclotomicField p = cyclotomicField r ⊔ cyclotomicField p) :
    SourceUniformConclusionR6.ConstituentConclusion chi r p :=
  of_fields chi r p P ((alpha_field_of_beta chi beta0 P E htrace).trans hbeta) hjoin

end Feit.SourceConstituentConclusionAssemblyR6
