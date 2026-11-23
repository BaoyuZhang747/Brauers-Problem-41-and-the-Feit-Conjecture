import Feit.ModularInertiaProjection
import Mathlib.RepresentationTheory.Coinduced

/-!
# The actual map into coinduction from the inertia component

The map sends `v` to the function `x ↦ projection (σ x v)`. The canonical
projection commutes with inertia. Its nonzero value on the chosen component
makes this map injective when the ambient representation is simple.
-/

noncomputable section
namespace Feit.ModularInertiaCoinduction

open Feit.NormalSubmoduleConjugation Feit.ModularInertiaComponent
  Feit.ModularInertiaProjection

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (N : Subgroup G) [N.Normal] (σ : Representation K G V)
  [Representation.IsIrreducible σ]
  (S : Submodule (MonoidAlgebra K N) (NormalModule N σ))
  [IsSimpleModule (MonoidAlgebra K N) S]

theorem projection_action (g : inertia N σ S) (v : NormalModule N σ) :
    (projection N σ S (σ (g : G) v)).val =
      σ (g : G) (projection N σ S v).val := by
  have hp : σ (g : G) (projection N σ S v).val ∈ component N σ S := by
    have hm : σ (g : G) (projection N σ S v).val ∈
        conjugate N σ g (component N σ S) :=
      ⟨(projection N σ S v).val, (projection N σ S v).property, rfl⟩
    rw [g.property] at hm
    exact hm
  have hr : v - (projection N σ S v).val ∈ otherComponents N σ S :=
    Submodule.sub_projection_mem (component_isCompl N σ S) v
  have hgr : σ (g : G) (v - (projection N σ S v).val) ∈ otherComponents N σ S :=
    otherComponents_stable N σ S g g.property ⟨_, hr, rfl⟩
  have he := projection_right N σ S _ hgr
  have hh : σ (g : G) (v - (projection N σ S v).val) =
      σ (g : G) v - σ (g : G) (projection N σ S v).val :=
    (σ (g : G)).map_sub
      ((Representation.asModuleEquiv (σ.comp N.subtype)) v)
      ((Representation.asModuleEquiv (σ.comp N.subtype)) (projection N σ S v).val)
  rw [hh] at he
  have he' : projection N σ S (σ (g : G) v) =
      projection N σ S (σ (g : G) (projection N σ S v).val) := by
    apply sub_eq_zero.mp
    exact ((projection N σ S).map_sub _ _).symm.trans he
  rw [projection_left N σ S _ hp] at he'
  exact congrArg Subtype.val he'

set_option backward.isDefEq.respectTransparency false in
/-- The same actual projection with the base field's scalars. -/
def projectionK : V →ₗ[K] (componentSubrepresentation N σ S).toSubmodule :=
  (projection N σ S).restrictScalars K

set_option backward.isDefEq.respectTransparency false in
/-- The literal equivariant-function map from the ambient representation. -/
def coindMap : Representation.IntertwiningMap σ
    (Representation.coind (inertia N σ S).subtype (representation N σ S)) where
  toLinearMap :=
    { toFun := fun v => ⟨fun x => projectionK N σ S (σ x v), by
        intro h x
        apply Subtype.ext
        change (projection N σ S (σ ((h : G) * x) v)).val =
          σ (h : G) (projection N σ S (σ x v)).val
        rw [map_mul]
        exact projection_action N σ S h (σ x v)⟩
      map_add' := by intro v w; apply Subtype.ext; funext x; simp
      map_smul' := by intro c v; apply Subtype.ext; funext x; simp }
  isIntertwining' g := by
    ext v x
    change (projectionK N σ S (σ x (σ g v))).val =
      (projectionK N σ S (σ (x * g) v)).val
    rw [map_mul]
    rfl

@[simp] theorem coindMap_apply (v : V) (x : G) :
    (coindMap N σ S v).val x = projectionK N σ S (σ x v) := rfl

theorem coindMap_ne_zero : coindMap N σ S ≠ 0 := by
  intro hz
  have hC : component N σ S ≠ ⊥ := (bot_lt_isotypicComponent S).ne'
  apply hC
  apply bot_unique
  intro v hv
  have he := congrArg (fun f => (f v).val 1) hz
  change projectionK N σ S (σ 1 v) = 0 at he
  have h1 : σ 1 v = v := by rw [map_one]; rfl
  rw [h1] at he
  change projection N σ S v = 0 at he
  rw [projection_left N σ S v hv] at he
  exact congrArg Subtype.val he

theorem coindMap_injective : Function.Injective (coindMap N σ S) :=
  (Representation.IsIrreducible.injective_or_eq_zero (coindMap N σ S)).resolve_right
    (coindMap_ne_zero N σ S)

theorem projection_noninertia (g : G) (hg : g ∉ inertia N σ S)
    (v : NormalModule N σ) (hv : v ∈ component N σ S) :
    projection N σ S (σ g v) = 0 := by
  apply projection_right
  apply (show conjugate N σ g (component N σ S) ≤ otherComponents N σ S from
    le_sSup ⟨Feit.ModularInertiaOrbit.conjugate_component_mem N σ S g, hg⟩)
  exact ⟨v, hv, rfl⟩

end Feit.ModularInertiaCoinduction
