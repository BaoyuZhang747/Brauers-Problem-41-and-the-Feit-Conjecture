import Feit.SolvableResidualChiefFactor
import Feit.ComponentSourceCondition
import Feit.BKNTPrimitiveInputs
import Mathlib.GroupTheory.IsSubnormal

/-!+# The actual chief simple factor satisfies the local source hypothesis

For finite groups we use the standard subnormal-section characterization of
composition factors: a simple quotient of a subnormal subgroup. The numerator
must be subnormal; an arbitrary subgroup section does not suffice. Mathlib's
`IsSubnormal` is equivalent to an actual finite normal chain. We do not claim
to construct a full composition series or prove Jordan--Hoelder here.

The chief-factor packet gives the stronger witness with a numerator normal
in the original group. The source cover below is actual finite universal
cover data, with its actual quantified character source condition. Its
existence is not supplied by this module.
-/

noncomputable section
namespace Feit

universe u

namespace SimpleGroups

/-- The finite-group subnormal-section convention for a composition factor.
Normality/subnormality are essential and retained explicitly. -/
def IsCompositionFactor (G : Type u) [Group G] [Finite G]
    (S : NonabelianFiniteSimpleGroup.{u}) : Prop :=
  ∃ H : Subgroup G, H.IsSubnormal ∧
    ∃ K : Subgroup H, ∃ _ : K.Normal, Nonempty (H ⧸ K ≃* S.Carrier)

/-- A genuine simple quotient of a normal subgroup has the required
subnormal numerator. No claim about arbitrary sections is used. -/
theorem isCompositionFactor_of_normal_quotient
    {G : Type u} [Group G] [Finite G] (S : NonabelianFiniteSimpleGroup.{u})
    (H : Subgroup G) [H.Normal] (K : Subgroup H) [K.Normal]
    (e : H ⧸ K ≃* S.Carrier) : IsCompositionFactor G S :=
  ⟨H, (inferInstance : H.Normal).isSubnormal, K, inferInstance, ⟨e⟩⟩

/-- Every composition-factor witness gives a simple section. This direction
does not assert the false converse for arbitrary subgroup sections. -/
theorem IsCompositionFactor.isSimpleSection
    {G : Type u} [Group G] [Finite G] {S : NonabelianFiniteSimpleGroup.{u}}
    (h : IsCompositionFactor G S) : IsSimpleSection G S := by
  obtain ⟨H, _, K, hK, ⟨e⟩⟩ := h
  letI := hK
  exact ⟨H, e.toMonoidHom.comp (QuotientGroup.mk' K),
    e.surjective.comp (QuotientGroup.mk'_surjective K)⟩

end SimpleGroups

/-- A specified finite universal cover of the actual simple group. Existence
and finiteness are explicit data, not silently inferred from a family tag. -/
structure FiniteUniversalCover (S : NonabelianFiniteSimpleGroup.{u}) where
  Carrier : Type u
  [group : Group Carrier]
  [finite : Finite Carrier]
  cover : UniversalPerfectCentralCover Carrier S.Carrier

attribute [instance] FiniteUniversalCover.group FiniteUniversalCover.finite

/-- The source branch has an actual finite universal-cover model and its
full quantified source condition. No source witness is asserted globally. -/
def HasCyclotomicSource (S : NonabelianFiniteSimpleGroup.{u}) : Prop :=
  ∃ T : FiniteUniversalCover S, CyclotomicSourceConditionOnCover T.cover

/-- A concrete local source hypothesis on composition factors, not sections. -/
def CompositionFactorSources (G : Type u) [Group G] [Finite G] : Prop :=
  ∀ S : NonabelianFiniteSimpleGroup.{u},
    SimpleGroups.IsCompositionFactor G S → HasCyclotomicSource S

/-- The exact branch certificates consumed downstream. The left certificate
is the reviewed BKNT consequence, not a definition of the inductive Feit
condition. Supplying it from that condition is an explicit literature step. -/
def CompositionFactorBranchInputs (G : Type u) [Group G] [Finite G] : Prop :=
  ∀ S : NonabelianFiniteSimpleGroup.{u}, SimpleGroups.IsCompositionFactor G S →
    BKNT.Theorem43Input S.Carrier ∨ HasCyclotomicSource S

namespace SolvableResidualChiefFactor.Data

variable {G : Type u} [Group G] [Finite G] (D : SolvableResidualChiefFactor.Data G)

/-- The selected simple direct factor occurs in the original group's
composition factors through its actual normal residual and actual kernel. -/
theorem simpleFactor_isCompositionFactor :
    SimpleGroups.IsCompositionFactor G D.simpleFactor := by
  obtain ⟨H, hH, K, hK, ⟨e⟩⟩ := D.normal_simple_factor_witness
  letI := hH
  letI := hK
  exact SimpleGroups.isCompositionFactor_of_normal_quotient D.simpleFactor H K e

/-- Apply the source condition precisely to this actual chief simple factor. -/
theorem source_of_compositionFactorSources (h : CompositionFactorSources G) :
    HasCyclotomicSource D.simpleFactor :=
  h D.simpleFactor D.simpleFactor_isCompositionFactor

/-- Route the two source-faithful branch certificates at this actual factor. -/
theorem branch_of_compositionFactorInputs (h : CompositionFactorBranchInputs G) :
    BKNT.Theorem43Input D.simpleFactor.Carrier ∨ HasCyclotomicSource D.simpleFactor :=
  h D.simpleFactor D.simpleFactor_isCompositionFactor

end SolvableResidualChiefFactor.Data
end Feit
