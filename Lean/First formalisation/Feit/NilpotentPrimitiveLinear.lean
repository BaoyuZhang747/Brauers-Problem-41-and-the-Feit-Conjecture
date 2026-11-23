import Feit.HomogeneousScalar
import Feit.HomogeneousQuotient

/-!
# Primitive ordinary characters of nilpotent groups are linear

The genuine faithful quotient retains homogeneous normal restrictions.
The abelian-normal-subgroup scalar argument and upper central series then
force degree one. The primitive endpoint uses only the already named
classical inertia-induction input to obtain homogeneous restriction.
There is no monomial-character input or assumed nilpotent degree conclusion.
-/

noncomputable section
namespace Feit

variable {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]

/-- Homogeneous normal restrictions force an ordinary irreducible of a
nilpotent group to be linear, without any faithfulness assumption. -/
theorem degree_one_of_nilpotent_homogeneous
    (χ : OrdinaryIrreducibleCharacter G) (hhom : χ.HasHomogeneousNormalRestrictions) :
    χ.degree = 1 := by
  simpa only [OrdinaryIrreducibleCharacter.faithfulQuotient_degree] using
    degree_one_of_faithful_nilpotent_homogeneous χ.faithfulQuotient
      χ.faithfulQuotient_injective (χ.hasHomogeneousNormalRestrictions_faithfulQuotient hhom)

/-- The nilpotent branch of the primitive reduction. All steps after the
explicit classical inertia-induction input are proved for actual characters. -/
theorem degree_one_of_primitive_nilpotent
    (hClifford : PrimitiveHomogeneous.CliffordInertiaInductionInput (G := G))
    (χ : OrdinaryIrreducibleCharacter G) (hp : χ.IsPrimitive) : χ.degree = 1 :=
  degree_one_of_nilpotent_homogeneous χ
    (χ.hasHomogeneousNormalRestrictions_of_primitive hClifford hp)

theorem not_primitive_of_nilpotent_nonlinear
    (hClifford : PrimitiveHomogeneous.CliffordInertiaInductionInput (G := G))
    (χ : OrdinaryIrreducibleCharacter G) (hχ : 1 < χ.degree) : ¬ χ.IsPrimitive := by
  intro hp
  have hd := degree_one_of_primitive_nilpotent hClifford χ hp
  omega

end Feit
