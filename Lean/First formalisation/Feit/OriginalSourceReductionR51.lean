import Feit.GlobalReductionTheorem

/-!
# Current original source-only primitive and global reduction

The updated manuscript's `red:primitive` and `red:global` require the source
condition itself. The retained semantic-alternative callers expose a separate
BKNT Definition-3.1-to-Theorem-4.3 input, which is unnecessary here. We use the
already proved original source branch, with the five precise established inputs
retained unchanged. No simple-family source inhabitant is asserted.

The actual component call in `PrimitiveSourceReplacementBranch.field_descent`
uses `⟨0, E.positive⟩`; the nonempty-component qualification is thus discharged
at this application. The standalone component lemma's printed d=0 convention
is not changed by these endpoints.
-/

namespace Feit.OriginalSourceReductionR51

variable
    (hStep : BKNT.SolvableQuotientStepInput.{0})
    (hClifford : ∀ (A : Type) [Group A] [Finite A],
      CliffordInertia.CliffordInertiaCorrespondenceInput (G := A))
    (hStructure : ChiefFactorStructure.FiniteCharacteristicallySimpleInput.{0})
    (hBrauer : ∀ (A : Type) [Group A] [Finite A], BrauerRealisationInput A)
    (hLadisch : ∀ (A : Type) [Group A] [Finite A], LadischReplacementInput A)

include hStep hClifford hStructure hBrauer hLadisch in
/-- Exact current `red:primitive`: source conditions on genuine composition
factors imply field descent on the prescribed original primitive character. -/
theorem original_primitive_field_descent
    (G : Type) [Group G] [Finite G] (hG : CompositionFactorSources G)
    (χ : OrdinaryIrreducibleCharacter G) (hp : χ.IsPrimitive) (hd : 1 < χ.degree) :
    ∃ H : Subgroup G, H < ⊤ ∧
      ∃ ψ : OrdinaryIrreducibleCharacter H, χ.field ≤ ψ.field := by
  exact PrimitiveReduction.field_descent_of_branch_inputs
    hStep hClifford hStructure hBrauer G (hLadisch G)
    (fun S hS => Or.inr (hG S hS)) χ hp hd

/-- The literal source-only class from the current global theorem. -/
def SourceSectionClass : ∀ (G : Type), [Group G] → Prop :=
  Assembly.SimpleSectionClass SimpleGroups.IsSimpleSection HasCyclotomicSource

theorem source_section_class_closed_under_subgroups :
    GroupClassClosedUnderSubgroups SourceSectionClass :=
  Assembly.actualSimpleSectionClass_closed_under_subgroups HasCyclotomicSource

include hStep hClifford hStructure hBrauer hLadisch in
/-- Every actual composition factor is a section; apply the original source
hypothesis at that same factor before invoking the retained primitive proof. -/
theorem original_primitive_descent_for_source_class :
    PrimitiveFieldDescent SourceSectionClass := by
  intro G _ _ hG χ hp hd
  obtain ⟨H, hH, ψ, hψ⟩ := original_primitive_field_descent
    hStep hClifford hStructure hBrauer hLadisch G
    (fun S hS => hG S hS.isSimpleSection) χ hp hd
  exact ⟨H, hH.ne, ψ, hψ⟩

include hStep hClifford hStructure hBrauer hLadisch in
/-- Exact current `red:global`: sources for the actual simple sections of G
give an element of the conductor order for each original irreducible character.
The source hypothesis is local to G; no universal family assertion is added. -/
theorem original_global_element_order
    (G : Type) [Group G] [Finite G] (hG : SourceSectionClass G)
    (χ : OrdinaryIrreducibleCharacter G) :
    ∃ g : G, orderOf g = characterConductor χ.character :=
  elementOrder_of_primitive_field_descent SourceSectionClass
    source_section_class_closed_under_subgroups
    (original_primitive_descent_for_source_class hStep hClifford hStructure hBrauer hLadisch)
    G hG χ

end Feit.OriginalSourceReductionR51

open Lean Elab Command in
run_cmd do
  for name in [``Feit.OriginalSourceReductionR51.original_primitive_field_descent,
      ``Feit.OriginalSourceReductionR51.source_section_class_closed_under_subgroups,
      ``Feit.OriginalSourceReductionR51.original_primitive_descent_for_source_class,
      ``Feit.OriginalSourceReductionR51.original_global_element_order] do
    match (← getEnv).find? name with
    | some (.thmInfo _) => logInfo m!"ORIGINAL_SOURCE_REDUCTION_EXPORT {name}"
    | _ => throwError "Missing original source theorem: {name}"
