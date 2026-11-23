import Feit.TypeALinearSourceContextR54
import Feit.TypeAUnitarySourceContextR54
import Feit.KnownTitsModelDispatchR54

/-! Extend the executable concrete-model dispatcher by the original linear
and unitary constructions. Their antecedent Context data and actual universal
cover maps are retained; in particular the original proper-Levi factories
remain internal obligations, not newly asserted published family theorems.
This is a partial dispatcher, with no all-family exhaustion claim. -/
noncomputable section
set_option Elab.async false
namespace Feit.TypeAKnownModelDispatchR54
open Matrix CenteredStandardSpecialUnitaryR3 BKNTKnownOriginalModelsR51

/-- Actual matrix models and original construction data for the same simple
group. The universal-cover map cannot be replaced by an order comparison. -/
inductive TypeAModel (S : NonabelianFiniteSimpleGroup.{0}) : Type 1 where
  | linear
      {F L : Type} [Field F] [Finite F] [Field L]
      [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
      {p n : ℕ} [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
      (D : TypeALinearSourceContextR54.Context (F := F) (L := L) (p := p) (n := n))
      (cover : UniversalPerfectCentralCover (SpecialLinearGroup (Fin n) F) S.Carrier) :
      TypeAModel S
  | unitary
      {F L : Type} [Field F] [Finite F] [Field L]
      [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
      {p n : ℕ} [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
      {K : Type} [Field K] [Algebra F K] [Algebra (ZMod p) K]
      {hquad : Module.finrank F K = 2} {iK : K →ₐ[F] L}
      (D : TypeAUnitarySourceContextR54.Context (F := F) (L := L) (p := p) (n := n)
        (K := K) (hquad := hquad) (iK := iK))
      (cover : UniversalPerfectCentralCover (standardSU F K hquad n) S.Carrier) :
      TypeAModel S

/-- Invoke the actual original family proof on exactly the supplied model
and universal cover. No source-condition result is a constructor field. -/
theorem type_a_has_source (S : NonabelianFiniteSimpleGroup.{0}) (D : TypeAModel S) :
    HasCyclotomicSource S := by
  cases D with
  | linear D cover =>
      exact TypeALinearSourceContextR54.has_source _ _ _ _ D S cover
  | unitary D cover =>
      exact TypeAUnitarySourceContextR54.has_source _ _ _ _ _ _ _ D S cover

/-- Established known models, the exact Tits model, or an actual original
type-A construction. All other family branches remain separate. -/
def Member (D : PublishedExceptionalModels.{0})
    (T S : NonabelianFiniteSimpleGroup.{0}) : Prop :=
  KnownTitsModelDispatchR54.Member D T S ∨ Nonempty (TypeAModel S)

theorem has_source
    (D : PublishedExceptionalModels.{0}) (published : PublishedStrongInputs D)
    (T : NonabelianFiniteSimpleGroup.{0})
    (data : TitsOriginalSourceConditionR54.PublishedData T.Carrier)
    (cover : FiniteUniversalCover T) (coverEquiv : T.Carrier ≃* cover.Carrier)
    (S : NonabelianFiniteSimpleGroup.{0}) (hS : Member D T S) :
    HasCyclotomicSource S := by
  change KnownTitsModelDispatchR54.Member D T S ∨ Nonempty (TypeAModel S) at hS
  rcases hS with hknown | htypeA
  · exact KnownTitsModelDispatchR54.has_source D published T data cover coverEquiv S hknown
  · obtain ⟨model⟩ := htypeA
    exact type_a_has_source S model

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

/-- The original element-order conclusion, conditional only on the exact
five reduction inputs and constructing a model in this layer for each actual
simple section. It does not assert that this layer exhausts all simple groups. -/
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

end Feit.TypeAKnownModelDispatchR54
