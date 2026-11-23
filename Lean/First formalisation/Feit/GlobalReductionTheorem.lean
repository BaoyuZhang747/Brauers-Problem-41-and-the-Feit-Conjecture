import Feit.PrimitiveReduction
import Feit.GlobalSemanticReduction

/-!
# The global reduction with its primitive step discharged

The global theorem now follows from the proved primitive reduction and the
proved conductor recursion. The only mathematical background inputs below
are the individually named published results; the hypothesis on actual
nonabelian simple sections is the manuscript's semantic alternative.

This is `red:global`, not the unconditional main Feit theorem. Verification
of the alternatives for all simple groups, including the manuscript's new
family constructions, is a separate obligation.
-/

namespace Feit.GlobalReductionTheorem

variable
    (hStep : BKNT.SolvableQuotientStepInput.{0})
    (hClifford : ∀ (A : Type) [Group A] [Finite A],
      CliffordInertia.CliffordInertiaCorrespondenceInput (G := A))
    (hStructure : ChiefFactorStructure.FiniteCharacteristicallySimpleInput.{0})
    (hBrauer : ∀ (A : Type) [Group A] [Finite A], BrauerRealisationInput A)
    (hLadisch : ∀ (A : Type) [Group A] [Finite A],
      LadischReplacementInput A)

include hStep hClifford hStructure hBrauer hLadisch

/-- The formerly open internal primitive premise is supplied by the checked
primitive proof. No primitive conclusion occurs among the hypotheses. -/
theorem primitiveCompositionFactorDescent :
    GlobalReduction.PrimitiveCompositionFactorDescent.{0} := by
  intro G _ _ hG χ hp hd
  obtain ⟨H, hH, ψ, hψ⟩ := PrimitiveReduction.field_descent_of_branch_inputs
    hStep hClifford hStructure hBrauer G (hLadisch G) hG χ hp hd
  exact ⟨H, hH.ne, ψ, hψ⟩

/-- `red:global`: the semantic alternatives on actual simple sections
give an element of the exact conductor order for every ordinary character. -/
theorem elementOrder_of_semantic_sections
    (hBKNT : BKNT.Theorem43FromInductiveInput.{0})
    (G : Type) [Group G] [Finite G]
    (hG : GlobalSemanticReduction.SectionClass G)
    (χ : OrdinaryIrreducibleCharacter G) :
    ∃ g : G, orderOf g = characterConductor χ.character :=
  GlobalSemanticReduction.elementOrder_of_semantic_sections hBKNT
    (primitiveCompositionFactorDescent hStep hClifford hStructure hBrauer hLadisch)
    G hG χ

/-- A later verification of all simple-group alternatives can be inserted
here. This theorem does not assert or assume a family classification proof. -/
theorem elementOrder_of_all_simple_alternatives
    (hBKNT : BKNT.Theorem43FromInductiveInput.{0})
    (hall : ∀ S : NonabelianFiniteSimpleGroup.{0}, GlobalSemanticReduction.SimpleAlternative S)
    (G : Type) [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G) :
    ∃ g : G, orderOf g = characterConductor χ.character :=
  elementOrder_of_semantic_sections hStep hClifford hStructure hBrauer hLadisch hBKNT
    G (fun S _ => hall S) χ

end Feit.GlobalReductionTheorem
