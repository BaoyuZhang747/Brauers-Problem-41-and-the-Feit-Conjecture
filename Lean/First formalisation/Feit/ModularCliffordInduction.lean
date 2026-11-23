import Feit.ModularInertiaCoinduction
import Feit.ModularInertiaInductionMap
import Feit.ModularInertiaSimplicity
import Mathlib.RepresentationTheory.FiniteIndex

/-!
# Actual modular Clifford induction from the inertia component

The concrete tensor evaluation followed by the projection-function map is
exactly Mathlib's induction-to-coinduction map. At finite index the latter is
bijective. This proves genuine representation equivalences, with no character
identity, Maschke hypothesis, or assumed Clifford correspondence.
-/

noncomputable section
namespace Feit.ModularCliffordInduction

open Feit.NormalSubmoduleConjugation Feit.ModularInertiaComponent
  Feit.ModularInertiaProjection Feit.ModularInertiaCoinduction
  Feit.ModularInertiaInductionMap

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (N : Subgroup G) [N.Normal] (σ : Representation K G V)
  [Representation.IsIrreducible σ]
  (S : Submodule (MonoidAlgebra K N) (NormalModule N σ))
  [IsSimpleModule (MonoidAlgebra K N) S]

attribute [local instance] Classical.propDecidable

theorem coindMap_translate (g x : G)
    (a : (componentSubrepresentation N σ S).toSubmodule) :
    (coindMap N σ S (σ g⁻¹ a.val)).val x =
      Rep.indToCoindAux (Rep.of (representation N σ S)) g a x := by
  rw [coindMap_apply]
  have hm : σ x (σ g⁻¹ a.val) = σ (x * g⁻¹) a.val :=
    congrArg (fun B : Module.End K V => B a.val) (map_mul σ x g⁻¹).symm
  rw [hm]
  unfold Rep.indToCoindAux
  simp only [LinearMap.pi_apply]
  split_ifs with h
  · apply Subtype.ext
    change (projection N σ S (σ (x * g⁻¹) a.val)).val = σ (x * g⁻¹) a.val
    have hp : σ (x * g⁻¹) a.val ∈ component N σ S :=
      (componentSubrepresentation N σ S).apply_mem_toSubmodule
        ⟨x * g⁻¹, QuotientGroup.rightRel_apply.mp
          ((QuotientGroup.rightRel (inertia N σ S)).symm h)⟩ a.property
    exact congrArg Subtype.val (projection_left N σ S _ hp)
  · change projection N σ S (σ (x * g⁻¹) a.val) = 0
    apply projection_noninertia N σ S _ _ a.val a.property
    exact fun hm => h ((QuotientGroup.rightRel (inertia N σ S)).symm
      (QuotientGroup.rightRel_apply.mpr hm))

theorem coind_evaluation :
    (coindMap N σ S).toLinearMap.comp (evaluation N σ S).toLinearMap =
      Rep.indToCoind (Rep.of (representation N σ S)) := by
  apply Representation.IndV.hom_ext
  intro g
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  funext x
  change (coindMap N σ S (evaluation N σ S
      (Representation.IndV.mk (inertia N σ S).subtype (representation N σ S) g a))).val x =
    (Rep.indToCoind (Rep.of (representation N σ S))
      (Representation.IndV.mk (inertia N σ S).subtype (representation N σ S) g a)).val x
  rw [evaluation_mk, coindMap_translate]
  simp [Rep.indToCoind]
  rfl

variable [(inertia N σ S).FiniteIndex]

theorem evaluation_injective : Function.Injective (evaluation N σ S) := by
  have hleft : Function.LeftInverse
      (Rep.coindToInd (Rep.of (representation N σ S)))
      (Rep.indToCoind (Rep.of (representation N σ S))) := by
    intro z
    exact LinearMap.congr_fun
      (Rep.indToCoind_coindToInd (Rep.of (representation N σ S))) z
  intro x y h
  apply hleft.injective
  have hc := congrArg (coindMap N σ S) h
  calc
    _ = coindMap N σ S (evaluation N σ S x) :=
      (LinearMap.congr_fun (coind_evaluation N σ S) x).symm
    _ = coindMap N σ S (evaluation N σ S y) := hc
    _ = _ := LinearMap.congr_fun (coind_evaluation N σ S) y

/-- The actual simple ambient representation is induced from its actual
simple inertia component. -/
def inductionEquiv : Representation.Equiv
    (Representation.ind (inertia N σ S).subtype (representation N σ S)) σ :=
  (evaluation N σ S).ofBijective
    ⟨evaluation_injective N σ S, evaluation_surjective N σ S⟩

theorem coindMap_surjective : Function.Surjective (coindMap N σ S) := by
  intro f
  refine ⟨evaluation N σ S (Rep.coindToInd (Rep.of (representation N σ S)) f), ?_⟩
  have h := LinearMap.congr_fun
    (Rep.coindToInd_indToCoind (Rep.of (representation N σ S))) f
  rw [← coind_evaluation N σ S] at h
  exact h

/-- The same result in the equivariant-function model. -/
def coinductionEquiv : Representation.Equiv σ
    (Representation.coind (inertia N σ S).subtype (representation N σ S)) :=
  (coindMap N σ S).ofBijective ⟨coindMap_injective N σ S, coindMap_surjective N σ S⟩

omit S [IsSimpleModule (MonoidAlgebra K N) S] [(inertia N σ S).FiniteIndex] in
/-- Finite-dimensional simple representations of finite groups have the
actual simple inertia correspondent and actual induction equivalence. -/
theorem exists_simple_inertia_induction [Finite G] [FiniteDimensional K V] :
    ∃ T : Submodule (MonoidAlgebra K N) (NormalModule N σ),
      IsSimpleModule (MonoidAlgebra K N) T ∧
      Representation.IsIrreducible (representation N σ T) ∧
      Nonempty (Representation.Equiv
        (Representation.ind (inertia N σ T).subtype (representation N σ T)) σ) := by
  obtain ⟨T, hT⟩ := Feit.ModularCliffordRestriction.exists_simple_normal_submodule N σ
  let : IsSimpleModule (MonoidAlgebra K N) T := hT
  exact ⟨T, hT, Feit.ModularInertiaSimplicity.representation_irreducible N σ T,
    ⟨inductionEquiv N σ T⟩⟩

end Feit.ModularCliffordInduction
