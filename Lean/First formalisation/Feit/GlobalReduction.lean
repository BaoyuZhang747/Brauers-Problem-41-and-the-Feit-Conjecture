import Feit.Assembly
import Feit.ChiefFactorSource

/-!
# The simple-section closure and conductor recursion in `red:global`

The class below uses actual subgroup-surjection sections. Its alternatives
are the precise BKNT theorem certificate consumed by the primitive branch,
or an actual finite universal cover with the quantified cyclotomic source
condition. The former is not a definition of the inductive Feit condition:
the literature implication from that condition remains a separate input.

Closure, conversion to genuine composition-factor inputs, and the final
conductor recursion are proved here. The primitive composition-factor descent
theorem is an explicitly named INTERNAL premise in the final conditional
assembly. No inhabitant of that premise is supplied, and this file does not
declare the manuscript's global theorem unconditionally proved.
-/

namespace Feit.GlobalReduction

universe u

open SimpleGroups

/-- The concrete two branch certificates used by the current primitive proof.
The left side is a theorem certificate, not the inductive Feit definition. -/
def SimpleBranchAlternative (S : NonabelianFiniteSimpleGroup.{u}) : Prop :=
  BKNT.Theorem43Input S.Carrier ∨ HasCyclotomicSource S

/-- Every nonabelian simple section is an actual surjective image of an
actual subgroup, and must carry one of the concrete branch certificates. -/
def SectionBranchClass : ∀ (G : Type u), [Group G] → Prop :=
  Assembly.SimpleSectionClass IsSimpleSection SimpleBranchAlternative

theorem sectionBranchClass_closed_under_subgroups :
    GroupClassClosedUnderSubgroups SectionBranchClass.{u} :=
  Assembly.actualSimpleSectionClass_closed_under_subgroups SimpleBranchAlternative

theorem sectionBranchClass_subgroup
    {G : Type u} [Group G] [Finite G] (hG : SectionBranchClass G) (H : Subgroup G) :
    SectionBranchClass H :=
  sectionBranchClass_closed_under_subgroups G hG H

theorem sectionBranchClass_of_surjective
    {G Q : Type u} [Group G] [Group Q] (f : G →* Q)
    (hf : Function.Surjective f) (hG : SectionBranchClass G) : SectionBranchClass Q :=
  Assembly.actualSimpleSectionClass_of_surjective SimpleBranchAlternative f hf hG

theorem sectionBranchClass_quotient
    {G : Type u} [Group G] (hG : SectionBranchClass G) (N : Subgroup G) [N.Normal] :
    SectionBranchClass (G ⧸ N) :=
  sectionBranchClass_of_surjective (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) hG

/-- The genuine subnormal-section composition-factor convention gives a
section. Thus the stronger global hypothesis supplies exactly the primitive
branch inputs, with no false assertion that composition factors are hereditary
under arbitrary subgroups. -/
theorem compositionFactorBranchInputs_of_sectionClass
    {G : Type u} [Group G] [Finite G] (hG : SectionBranchClass G) :
    CompositionFactorBranchInputs G := by
  intro S hS
  exact hG S hS.isSimpleSection

/-- In particular, the branch inputs required after descent to any proper
subgroup follow from the original section hypothesis. -/
theorem subgroup_compositionFactorBranchInputs
    {G : Type u} [Group G] [Finite G] (hG : SectionBranchClass G) (H : Subgroup G) :
    CompositionFactorBranchInputs H :=
  compositionFactorBranchInputs_of_sectionClass (sectionBranchClass_subgroup hG H)

/-- Apply the global hypothesis to the actual chief simple factor selected
from a subgroup during the primitive reduction. -/
theorem chiefFactor_branch
    {G : Type u} [Group G] [Finite G] (hG : SectionBranchClass G) (H : Subgroup G)
    (D : SolvableResidualChiefFactor.Data H) : SimpleBranchAlternative D.simpleFactor :=
  D.branch_of_compositionFactorInputs (subgroup_compositionFactorBranchInputs hG H)

/-- OPEN INTERNAL premise: the primitive nonlinear descent asserted in
`red:primitive`, now stated on actual composition-factor branch certificates.
This is not an external literature input or an asserted theorem. -/
def PrimitiveCompositionFactorDescent : Prop :=
  ∀ (G : Type u) [Group G] [Finite G], CompositionFactorBranchInputs G →
    ∀ χ : OrdinaryIrreducibleCharacter G, χ.IsPrimitive → 1 < χ.degree →
      ∃ H : Subgroup G, H ≠ ⊤ ∧
        ∃ ψ : OrdinaryIrreducibleCharacter H, χ.field ≤ ψ.field

/-- Restrict the explicit internal primitive premise to the proved
subgroup-closed class of actual simple sections. -/
theorem primitiveFieldDescent_of_compositionFactorDescent
    (hprimitive : PrimitiveCompositionFactorDescent.{u}) :
    PrimitiveFieldDescent SectionBranchClass.{u} := by
  intro G _ _ hG χ hp hd
  exact hprimitive G (compositionFactorBranchInputs_of_sectionClass hG) χ hp hd

/-- The conditional `red:global` conductor step. The linear and imprimitive
cases, strict decrease of the original subgroup order, conductor divisibility,
and the final power/inclusion of an element are all already proved in Descent.
The primitive descent premise remains visible and is not discharged here. -/
theorem elementOrder_of_primitive_compositionFactorDescent
    (hprimitive : PrimitiveCompositionFactorDescent.{u})
    (G : Type u) [Group G] [Finite G] (hG : SectionBranchClass G)
    (χ : OrdinaryIrreducibleCharacter G) :
    ∃ g : G, orderOf g = characterConductor χ.character :=
  elementOrder_of_primitive_field_descent SectionBranchClass
    sectionBranchClass_closed_under_subgroups
    (primitiveFieldDescent_of_compositionFactorDescent hprimitive) G hG χ

/-- A universal verification of the concrete simple-group alternatives
supplies the local section hypothesis without any classification assumption
being hidden in the group geometry. -/
theorem sectionBranchClass_of_all_simple_branches
    (hall : ∀ S : NonabelianFiniteSimpleGroup.{u}, SimpleBranchAlternative S)
    (G : Type u) [Group G] : SectionBranchClass G := by
  intro S _
  exact hall S

/-- Global assembly remains explicitly conditional on both simple-branch
verification and the internal primitive theorem. -/
theorem elementOrder_of_all_simple_branches
    (hall : ∀ S : NonabelianFiniteSimpleGroup.{u}, SimpleBranchAlternative S)
    (hprimitive : PrimitiveCompositionFactorDescent.{u})
    (G : Type u) [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G) :
    ∃ g : G, orderOf g = characterConductor χ.character :=
  elementOrder_of_primitive_compositionFactorDescent hprimitive G
    (sectionBranchClass_of_all_simple_branches hall G) χ

end Feit.GlobalReduction
