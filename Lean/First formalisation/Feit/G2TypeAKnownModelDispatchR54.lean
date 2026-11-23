import Feit.TypeAKnownModelDispatchR54
import Feit.G2OriginalCoverSourceConditionR54

/-! Add the executable G2 raw-cover producer to the current model dispatcher.
The all-character raw-case allocation remains an INTERNAL construction
obligation, as in the family's native theorem; it is not relabelled as a
published input. No matched pair or source result is stored in a model.
Actual universal covers and original simple sections are preserved. -/
noncomputable section
set_option Elab.async false
namespace Feit.G2TypeAKnownModelDispatchR54
open BKNTKnownOriginalModelsR51

/-- An actual cover together with the still-internal original raw-case factory. -/
structure G2Model (S : NonabelianFiniteSimpleGroup.{0}) : Type 1 where
  cover : FiniteUniversalCover S
  cases : ∀ chi : Irr cover.Carrier,
    Nonempty (G2OriginalCoverSourceConditionR54.RawCase cover.Carrier chi)

theorem g2_has_source (S : NonabelianFiniteSimpleGroup.{0}) (D : G2Model S) :
    HasCyclotomicSource S :=
  G2OriginalCoverSourceConditionR54.has_source S D.cover D.cases

/-- Existing known/Tits/type-A models, or this exact original G2 cover model. -/
def Member (D : PublishedExceptionalModels.{0})
    (T S : NonabelianFiniteSimpleGroup.{0}) : Prop :=
  TypeAKnownModelDispatchR54.Member D T S ∨ Nonempty (G2Model S)

theorem has_source
    (D : PublishedExceptionalModels.{0}) (published : PublishedStrongInputs D)
    (T : NonabelianFiniteSimpleGroup.{0})
    (data : TitsOriginalSourceConditionR54.PublishedData T.Carrier)
    (cover : FiniteUniversalCover T) (coverEquiv : T.Carrier ≃* cover.Carrier)
    (S : NonabelianFiniteSimpleGroup.{0}) (hS : Member D T S) :
    HasCyclotomicSource S := by
  change TypeAKnownModelDispatchR54.Member D T S ∨ Nonempty (G2Model S) at hS
  rcases hS with hprevious | hg2
  · exact TypeAKnownModelDispatchR54.has_source D published T data cover coverEquiv S hprevious
  · obtain ⟨model⟩ := hg2
    exact g2_has_source S model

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

/-- The manuscript's original element-order conclusion on this model layer.
This does not assert that the partial layer exhausts all finite simple groups. -/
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

end Feit.G2TypeAKnownModelDispatchR54
