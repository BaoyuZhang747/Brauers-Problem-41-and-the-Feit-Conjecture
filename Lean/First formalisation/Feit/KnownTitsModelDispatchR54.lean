import Feit.BKNTKnownOriginalModelsR51
import Feit.TitsOriginalSourceConditionR54
import Feit.OriginalSourceReductionR51

/-! An executable first layer of the original model dispatcher. Membership
means one of the five published families or an actual isomorphism to the
specified Tits model. The source condition is constructed by the two retained
producers. This layer is deliberately not an exhaustive classification of
simple groups; further original family layers must be attached separately.
-/
noncomputable section
set_option Elab.async false
namespace Feit.KnownTitsModelDispatchR54
open BKNTKnownOriginalModelsR51

/-- Actual model membership, with no character-theoretic result as a field. -/
def Member (D : PublishedExceptionalModels.{0})
    (T S : NonabelianFiniteSimpleGroup.{0}) : Prop :=
  IsKnownModel D S ∨ Nonempty (T.Carrier ≃* S.Carrier)

/-- Dispatch to the precise known-family certificate or the constructed Tits
all-row source condition, then transport the same cover to the actual S. -/
theorem has_source
    (D : PublishedExceptionalModels.{0}) (published : PublishedStrongInputs D)
    (T : NonabelianFiniteSimpleGroup.{0})
    (data : TitsOriginalSourceConditionR54.PublishedData T.Carrier)
    (cover : FiniteUniversalCover T) (coverEquiv : T.Carrier ≃* cover.Carrier)
    (S : NonabelianFiniteSimpleGroup.{0}) (hS : Member D T S) :
    HasCyclotomicSource S := by
  change IsKnownModel D S ∨ Nonempty (T.Carrier ≃* S.Carrier) at hS
  rcases hS with hknown | htits
  · exact original_known_families_have_source D published S hknown
  · obtain ⟨e⟩ := htits
    exact hasCyclotomicSource_of_equiv e
      (TitsOriginalSourceConditionR54.has_source_of_cover_equiv data T cover coverEquiv)

/-- Only the actual simple sections of this G are classified into this
constructed layer; no universal family-source premise is introduced. -/
theorem source_section_class
    (D : PublishedExceptionalModels.{0}) (published : PublishedStrongInputs D)
    (T : NonabelianFiniteSimpleGroup.{0})
    (data : TitsOriginalSourceConditionR54.PublishedData T.Carrier)
    (cover : FiniteUniversalCover T) (coverEquiv : T.Carrier ≃* cover.Carrier)
    (G : Type) [Group G]
    (hG : ∀ S, SimpleGroups.IsSimpleSection G S → Member D T S) :
    OriginalSourceReductionR51.SourceSectionClass G := by
  intro S hS
  exact has_source D published T data cover coverEquiv S (hG S hS)

/-- The exact final element-order conclusion for groups whose actual simple
sections lie in this constructed layer. Other families remain separate. -/
theorem element_order
    (D : PublishedExceptionalModels.{0}) (published : PublishedStrongInputs D)
    (T : NonabelianFiniteSimpleGroup.{0})
    (data : TitsOriginalSourceConditionR54.PublishedData T.Carrier)
    (cover : FiniteUniversalCover T) (coverEquiv : T.Carrier ≃* cover.Carrier)
    (hStep : BKNT.SolvableQuotientStepInput.{0})
    (hClifford : ∀ (A : Type) [Group A] [Finite A],
      CliffordInertia.CliffordInertiaCorrespondenceInput (G := A))
    (hStructure : ChiefFactorStructure.FiniteCharacteristicallySimpleInput.{0})
    (hBrauer : ∀ (A : Type) [Group A] [Finite A], BrauerRealisationInput A)
    (hLadisch : ∀ (A : Type) [Group A] [Finite A], LadischReplacementInput A)
    (G : Type) [Group G] [Finite G]
    (hG : ∀ S, SimpleGroups.IsSimpleSection G S → Member D T S)
    (chi : OrdinaryIrreducibleCharacter G) :
    ∃ g : G, orderOf g = characterConductor chi.character :=
  OriginalSourceReductionR51.original_global_element_order
    hStep hClifford hStructure hBrauer hLadisch G
    (source_section_class D published T data cover coverEquiv G hG) chi

end Feit.KnownTitsModelDispatchR54
