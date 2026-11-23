import Feit.SimpleGroups
import Feit.Descent

/-!
# Auxiliary assembly reductions

The results here prove logical routing from explicit inputs. They are not the
manuscript's simple-group theorem, primitive descent theorem, or main Feit
theorem. Classification, concrete family recognition, the definitions of the
two character-theoretic alternatives, the new family proofs, and the internal
primitive/global reductions remain separate obligations. There is deliberately
no unconditional exported `mainFeit` declaration.
-/

universe u v

namespace Feit.Assembly

open Feit.SimpleGroups

/-- The two alternatives are kept distinct; a source condition is not silently
identified with the literature's inductive Feit condition. -/
def SimpleAlternative
    (inductiveCondition sourceCondition : NonabelianFiniteSimpleGroup.{u} → Prop)
    (S : NonabelianFiniteSimpleGroup.{u}) : Prop :=
  inductiveCondition S ∨ sourceCondition S

/-- Auxiliary exhaustive case routing. Every mathematical input remains visible
in the theorem parameters, including the unproved manuscript family package. -/
theorem alternative_of_family_inputs
    {member : FamilyMembership.{u}}
    {inductiveCondition sourceCondition : NonabelianFiniteSimpleGroup.{u} → Prop}
    (classification : ClassificationInput member)
    (published : PublishedInductiveVerifications member inductiveCondition)
    (manuscript : ManuscriptSourceObligations member sourceCondition)
    (S : NonabelianFiniteSimpleGroup.{u}) :
    SimpleAlternative inductiveCondition sourceCondition S := by
  obtain ⟨family, hS⟩ := classification.exhaustive S
  cases family with
  | published f => exact Or.inl (published.for_family f S hS)
  | manuscript f => exact Or.inr (manuscript.for_family f S hS)

/-- A local condition on a specified relation. Composition-factor and
simple-section relations must be instantiated separately: they are not equal. -/
def LocalSimpleCondition {GroupObject : Type v}
    (occurs : NonabelianFiniteSimpleGroup.{u} → GroupObject → Prop)
    (condition : NonabelianFiniteSimpleGroup.{u} → Prop)
    (G : GroupObject) : Prop :=
  ∀ S, occurs S G → condition S

theorem localCondition_of_global {GroupObject : Type v}
    {occurs : NonabelianFiniteSimpleGroup.{u} → GroupObject → Prop}
    {condition : NonabelianFiniteSimpleGroup.{u} → Prop}
    (hAll : ∀ S, condition S) (G : GroupObject) :
    LocalSimpleCondition occurs condition G := by
  intro S _
  exact hAll S

/-- The hereditary step used with actual section transitivity. It does not claim
that composition-factor hypotheses are automatically hereditary to subgroups. -/
theorem localCondition_of_section {GroupObject : Type v}
    {isSection : GroupObject → GroupObject → Prop}
    {simpleSection : NonabelianFiniteSimpleGroup.{u} → GroupObject → Prop}
    {condition : NonabelianFiniteSimpleGroup.{u} → Prop}
    (transitive : ∀ {S H G}, simpleSection S H → isSection H G → simpleSection S G)
    {H G : GroupObject} (hHG : isSection H G)
    (hG : LocalSimpleCondition simpleSection condition G) :
    LocalSimpleCondition simpleSection condition H := by
  intro S hSH
  exact hG S (transitive hSH hHG)

/-- Route family inputs to a reduction whose hypotheses use composition factors.
The supplied reduction is an OPEN internal manuscript obligation, not literature
and not an already proved primitive-descent theorem. `Conclusion` is deliberately
abstract here: actual characters and proper subgroups must be supplied later. -/
theorem conclusion_from_composition_factor_reduction {GroupObject : Type v}
    {member : FamilyMembership.{u}}
    {inductiveCondition sourceCondition : NonabelianFiniteSimpleGroup.{u} → Prop}
    {compositionFactor : NonabelianFiniteSimpleGroup.{u} → GroupObject → Prop}
    {Conclusion : GroupObject → Prop}
    (classification : ClassificationInput member)
    (published : PublishedInductiveVerifications member inductiveCondition)
    (manuscript : ManuscriptSourceObligations member sourceCondition)
    (reduction : ∀ G, LocalSimpleCondition compositionFactor
      (SimpleAlternative inductiveCondition sourceCondition) G → Conclusion G)
    (G : GroupObject) : Conclusion G := by
  apply reduction G
  exact localCondition_of_global
    (alternative_of_family_inputs classification published manuscript) G

/-- Route family inputs to a reduction whose hypotheses use simple sections.
This preserves the stronger local hypothesis of the manuscript's global
reduction instead of replacing it with composition factors. -/
theorem conclusion_from_simple_section_reduction {GroupObject : Type v}
    {member : FamilyMembership.{u}}
    {inductiveCondition sourceCondition : NonabelianFiniteSimpleGroup.{u} → Prop}
    {simpleSection : NonabelianFiniteSimpleGroup.{u} → GroupObject → Prop}
    {Conclusion : GroupObject → Prop}
    (classification : ClassificationInput member)
    (published : PublishedInductiveVerifications member inductiveCondition)
    (manuscript : ManuscriptSourceObligations member sourceCondition)
    (reduction : ∀ G, LocalSimpleCondition simpleSection
      (SimpleAlternative inductiveCondition sourceCondition) G → Conclusion G)
    (G : GroupObject) : Conclusion G := by
  apply reduction G
  exact localCondition_of_global
    (alternative_of_family_inputs classification published manuscript) G

/-- The simple-section hypothesis as a class of actual groups. The relation is
parameterized for the generic closure lemma; the concrete wrapper below uses
`IsSimpleSection`, not an uninterpreted relation. -/
def SimpleSectionClass
    (simpleSection : ∀ (G : Type u), [Group G] →
      NonabelianFiniteSimpleGroup.{u} → Prop)
    (condition : NonabelianFiniteSimpleGroup.{u} → Prop) :
    ∀ (G : Type u), [Group G] → Prop :=
  fun G _ => ∀ S, simpleSection G S → condition S

/-- Heredity of simple sections gives the subgroup closure required by the
actual cardinality-descent theorem. -/
theorem simpleSectionClass_closed_under_subgroups
    (simpleSection : ∀ (G : Type u), [Group G] →
      NonabelianFiniteSimpleGroup.{u} → Prop)
    (condition : NonabelianFiniteSimpleGroup.{u} → Prop)
    (hereditary : ∀ (G : Type u) [Group G] [Finite G]
      (H : Subgroup G) (S : NonabelianFiniteSimpleGroup.{u}),
      simpleSection H S → simpleSection G S) :
    GroupClassClosedUnderSubgroups (SimpleSectionClass simpleSection condition) := by
  intro G _ _ hG H S hS
  exact hG S (hereditary G H S hS)

/-- The concrete class of groups whose actual simple sections satisfy a given
condition is closed under actual subgroups. -/
theorem actualSimpleSectionClass_closed_under_subgroups
    (condition : NonabelianFiniteSimpleGroup.{u} → Prop) :
    GroupClassClosedUnderSubgroups (SimpleSectionClass IsSimpleSection condition) := by
  intro G _ _ hG H S hS
  exact hG S (isSimpleSection_of_subgroup G H S hS)

/-- The same concrete simple-section class is closed under surjective images,
and hence under the quotient maps used in the global reduction. -/
theorem actualSimpleSectionClass_of_surjective
    {G Q : Type u} [Group G] [Group Q]
    (condition : NonabelianFiniteSimpleGroup.{u} → Prop)
    (f : G →* Q) (hf : Function.Surjective f)
    (hG : SimpleSectionClass IsSimpleSection condition G) :
    SimpleSectionClass IsSimpleSection condition Q := by
  intro S hS
  exact hG S (isSimpleSection_of_surjective f hf S hS)

/-- A conditional assembly with a concrete element-order conclusion.

This does NOT close `main:feit`. Classification/recognition, published inductive
inputs, manuscript source-family proofs, and the primitive nonlinear descent
rule all remain explicit inputs. Actual simple sections and their subgroup
heredity are defined and proved above.
Unlike an abstract conclusion interface, the conclusion here concerns an actual
ordinary irreducible character, its field's conductor, and an element of the
original group. The linear case and cardinality induction are supplied by
`elementOrder_of_primitive_field_descent`.
-/
theorem elementOrder_from_open_internal_descent
    {member : FamilyMembership.{u}}
    {inductiveCondition sourceCondition : NonabelianFiniteSimpleGroup.{u} → Prop}
    (classification : ClassificationInput member)
    (published : PublishedInductiveVerifications member inductiveCondition)
    (manuscript : ManuscriptSourceObligations member sourceCondition)
    (hprimitive : PrimitiveFieldDescent (SimpleSectionClass IsSimpleSection
      (SimpleAlternative inductiveCondition sourceCondition)))
    (G : Type u) [Group G] [Finite G]
    (χ : OrdinaryIrreducibleCharacter G) :
    HasElementOrder G (conductor χ.field) := by
  apply elementOrder_of_primitive_field_descent
    (SimpleSectionClass IsSimpleSection (SimpleAlternative inductiveCondition sourceCondition))
    (actualSimpleSectionClass_closed_under_subgroups
      (SimpleAlternative inductiveCondition sourceCondition))
    hprimitive G ?_ χ
  intro S _
  exact alternative_of_family_inputs classification published manuscript S

end Feit.Assembly
