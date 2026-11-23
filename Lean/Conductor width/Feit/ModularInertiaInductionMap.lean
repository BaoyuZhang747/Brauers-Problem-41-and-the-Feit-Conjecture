import Feit.ModularInertiaComponent
import Mathlib.RepresentationTheory.Induced

/-!
# The genuine induction map from the inertia component

On Mathlib's coinvariant tensor model this map sends `[g ⊗ v]` to
`σ(g⁻¹)v`. The nonscalar compatibility is checked from the actual restricted
action. The construction is the explicit induction adjunction formula.
-/

noncomputable section
namespace Feit.ModularInertiaInductionMap

open Feit.NormalSubmoduleConjugation Feit.ModularInertiaComponent
open scoped TensorProduct

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (N : Subgroup G) [N.Normal] (σ : Representation K G V)
  (S : Submodule (MonoidAlgebra K N) (NormalModule N σ))

set_option backward.isDefEq.respectTransparency false in
/-- Actual tensor-coinvariant evaluation, with no Clifford premise. -/
def evaluation : Representation.IntertwiningMap
    (Representation.ind (inertia N σ S).subtype (representation N σ S)) σ where
  toLinearMap := Representation.Coinvariants.lift _
    (TensorProduct.lift <| (Finsupp.lift _ _ _ fun g =>
      σ g⁻¹ ∘ₗ (componentSubrepresentation N σ S).toSubmodule.subtype) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv K).toLinearMap)
    fun h => by
      ext g a
      simp only [LinearMap.coe_comp, Function.comp_apply, MonoidAlgebra.lsingle_apply]
      simp [Representation.ofMulAction_single, mul_inv_rev, Module.End.mul_apply,
        Subrepresentation.toRepresentation]
  isIntertwining' g := by
    ext h a
    simp [mul_inv_rev, Module.End.mul_apply]

@[simp] theorem evaluation_mk (g : G)
    (a : (componentSubrepresentation N σ S).toSubmodule) :
    evaluation N σ S (Representation.IndV.mk (inertia N σ S).subtype
      (representation N σ S) g a) = σ g⁻¹ a.val := by
  simp [evaluation]

theorem evaluation_ne_zero [IsSimpleModule (MonoidAlgebra K N) S] :
    evaluation N σ S ≠ 0 := by
  intro hz
  apply (bot_lt_isotypicComponent S).ne'
  apply bot_unique
  intro v hv
  let a : (componentSubrepresentation N σ S).toSubmodule := ⟨v, hv⟩
  have he := congrArg (fun f => f (Representation.IndV.mk (inertia N σ S).subtype
    (representation N σ S) 1 a)) hz
  change evaluation N σ S (Representation.IndV.mk (inertia N σ S).subtype
    (representation N σ S) 1 a) = 0 at he
  change v = 0
  apply (Representation.asModuleEquiv (σ.comp N.subtype)).injective
  change a.val = 0
  simpa only [evaluation_mk, inv_one, map_one, Module.End.one_apply, map_zero] using he

theorem evaluation_surjective [IsSimpleModule (MonoidAlgebra K N) S]
    [Representation.IsIrreducible σ] : Function.Surjective (evaluation N σ S) :=
  (Representation.IsIrreducible.surjective_or_eq_zero (evaluation N σ S)).resolve_right
    (evaluation_ne_zero N σ S)

end Feit.ModularInertiaInductionMap
