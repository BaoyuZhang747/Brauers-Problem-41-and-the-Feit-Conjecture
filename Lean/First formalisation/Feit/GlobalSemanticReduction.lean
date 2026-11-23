import Feit.GlobalReduction
import Feit.BKNTInductiveCondition

/-!
# Semantic simple-section alternatives in the global reduction

The left alternative is the actual BKNT Definition 3.1 certificate on a
finite universal cover. It is not identified with the conclusion of BKNT
Theorem 4.3. The latter implication remains a separately named published
input. The right alternative is the actual cyclotomic source condition.

This module proves subgroup and quotient closure and the conductor recursion
from these alternatives. The internal primitive composition-factor descent
theorem remains an explicit premise; this conditional assembly does not
assert that the remaining primitive reduction has been completed.
-/

namespace Feit.GlobalSemanticReduction

universe u

open SimpleGroups

/-- The semantic alternatives used by the manuscript's global hypothesis. -/
def SimpleAlternative (S : NonabelianFiniteSimpleGroup.{u}) : Prop :=
  BKNT.HasInductiveFeitCertificate S ∨ HasCyclotomicSource S

/-- All nonabelian simple sections, using actual subgroup-surjection data. -/
def SectionClass : ∀ (G : Type u), [Group G] → Prop :=
  Assembly.SimpleSectionClass IsSimpleSection SimpleAlternative

theorem sectionClass_closed_under_subgroups :
    GroupClassClosedUnderSubgroups SectionClass.{u} :=
  Assembly.actualSimpleSectionClass_closed_under_subgroups SimpleAlternative

theorem sectionClass_subgroup
    {G : Type u} [Group G] [Finite G] (hG : SectionClass G) (H : Subgroup G) :
    SectionClass H :=
  sectionClass_closed_under_subgroups G hG H

theorem sectionClass_of_surjective
    {G Q : Type u} [Group G] [Group Q] (f : G →* Q)
    (hf : Function.Surjective f) (hG : SectionClass G) : SectionClass Q :=
  Assembly.actualSimpleSectionClass_of_surjective SimpleAlternative f hf hG

theorem sectionClass_quotient
    {G : Type u} [Group G] (hG : SectionClass G) (N : Subgroup G) [N.Normal] :
    SectionClass (G ⧸ N) :=
  sectionClass_of_surjective (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) hG

/-- Only the named published implication converts the semantic left
alternative to the branch theorem certificate. -/
theorem sectionBranchClass_of_semantic
    (published : BKNT.Theorem43FromInductiveInput.{u})
    {G : Type u} [Group G] (hG : SectionClass G) :
    GlobalReduction.SectionBranchClass G := by
  intro S hS
  exact (hG S hS).imp (published S) id

/-- The actual composition factors required in a subgroup's primitive
reduction are supplied by the stronger original simple-section hypothesis. -/
theorem subgroup_compositionFactorBranchInputs
    (published : BKNT.Theorem43FromInductiveInput.{u})
    {G : Type u} [Group G] [Finite G] (hG : SectionClass G) (H : Subgroup G) :
    CompositionFactorBranchInputs H :=
  BKNT.compositionFactorBranchInputs_of_semantic_alternatives published H
    (fun S hS => sectionClass_subgroup hG H S hS.isSimpleSection)

/-- The internal primitive theorem and the external published implication
remain separate, visible premises. -/
theorem primitiveFieldDescent_of_compositionFactorDescent
    (published : BKNT.Theorem43FromInductiveInput.{u})
    (hprimitive : GlobalReduction.PrimitiveCompositionFactorDescent.{u}) :
    PrimitiveFieldDescent SectionClass.{u} := by
  intro G _ _ hG χ hp hd
  exact hprimitive G
    (GlobalReduction.compositionFactorBranchInputs_of_sectionClass
      (sectionBranchClass_of_semantic published hG)) χ hp hd

/-- Conditional `red:global`: the semantic section hypothesis, the explicit
published BKNT implication, and the internal primitive descent yield an
actual group element of the character conductor order. -/
theorem elementOrder_of_semantic_sections
    (published : BKNT.Theorem43FromInductiveInput.{u})
    (hprimitive : GlobalReduction.PrimitiveCompositionFactorDescent.{u})
    (G : Type u) [Group G] [Finite G] (hG : SectionClass G)
    (χ : OrdinaryIrreducibleCharacter G) :
    ∃ g : G, orderOf g = characterConductor χ.character :=
  elementOrder_of_primitive_field_descent SectionClass sectionClass_closed_under_subgroups
    (primitiveFieldDescent_of_compositionFactorDescent published hprimitive) G hG χ

/-- A verification of the actual alternatives for every nonabelian finite
simple group supplies the section hypothesis for every finite group. -/
theorem elementOrder_of_all_simple_alternatives
    (published : BKNT.Theorem43FromInductiveInput.{u})
    (hprimitive : GlobalReduction.PrimitiveCompositionFactorDescent.{u})
    (hall : ∀ S : NonabelianFiniteSimpleGroup.{u}, SimpleAlternative S)
    (G : Type u) [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G) :
    ∃ g : G, orderOf g = characterConductor χ.character :=
  elementOrder_of_semantic_sections published hprimitive G (fun S _ => hall S) χ

end Feit.GlobalSemanticReduction
