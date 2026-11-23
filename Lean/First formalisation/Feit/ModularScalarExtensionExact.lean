import Feit.IntegralReduction
import Feit.SimpleRepresentationClasses
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! Actual extension of group-algebra modules along a coefficient-field
extension. Exactness, rather than preservation of simple modules, is used.
An extended simple module may split, and no irreducibility claim is made. -/

noncomputable section
namespace Feit.ModularScalarExtension

open scoped TensorProduct

universe u
variable {k E G M N P : Type u} [Field k] [Field E] [Algebra k E] [Group G]
  [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
  [IsScalarTower k (MonoidAlgebra k G) M]
  [AddCommGroup N] [Module k N] [Module (MonoidAlgebra k G) N]
  [IsScalarTower k (MonoidAlgebra k G) N]
  [AddCommGroup P] [Module k P] [Module (MonoidAlgebra k G) P]
  [IsScalarTower k (MonoidAlgebra k G) P]

abbrev extendedRepresentation (E : Type u) [Field E] [Algebra k E] :=
  IntegralReduction.baseChange (k := E)
    (GroupAlgebraRepresentation.representation (K := k) (G := G) (M := M))

abbrev Extended (E : Type u) [Field E] [Algebra k E] :=
  (extendedRepresentation (E := E) (k := k) (G := G) (M := M)).asModule

instance [FiniteDimensional k M] : FiniteDimensional E (Extended (k := k) (G := G) (M := M) E) :=
  (extendedRepresentation (E := E) (k := k) (G := G) (M := M)).asModuleEquiv.symm.finiteDimensional

instance [FiniteDimensional k M] :
    IsNoetherian (MonoidAlgebra E G) (Extended (k := k) (G := G) (M := M) E) :=
  isNoetherian_of_tower E
    ((extendedRepresentation (E := E) (k := k) (G := G) (M := M)).asModuleEquiv.isNoetherian_iff.mpr
      (inferInstanceAs (IsNoetherian E (E ⊗[k] M))))

instance [FiniteDimensional k M] :
    IsArtinian (MonoidAlgebra E G) (Extended (k := k) (G := G) (M := M) E) :=
  isArtinian_of_tower E
    ((extendedRepresentation (E := E) (k := k) (G := G) (M := M)).asModuleEquiv.isArtinian_iff.mpr
      (inferInstanceAs (IsArtinian E (E ⊗[k] M))))

def mapIntertwiner (f : M →ₗ[MonoidAlgebra k G] N) :
    Representation.IntertwiningMap
      (extendedRepresentation (E := E) (k := k) (G := G) (M := M))
      (extendedRepresentation (E := E) (k := k) (G := G) (M := N)) where
  toLinearMap := (f.restrictScalars k).baseChange E
  isIntertwining' g := by
    ext m
    change (1 : E) ⊗ₜ[k] f ((MonoidAlgebra.single g (1 : k)) • m) =
      (1 : E) ⊗ₜ[k] ((MonoidAlgebra.single g (1 : k)) • f m)
    rw [f.map_smul]

def map (f : M →ₗ[MonoidAlgebra k G] N) :
    Extended (k := k) (G := G) (M := M) E →ₗ[MonoidAlgebra E G]
      Extended (k := k) (G := G) (M := N) E :=
  Representation.IntertwiningMap.equivLinearMapAsModule _ _ (mapIntertwiner (E := E) f)

theorem map_injective (f : M →ₗ[MonoidAlgebra k G] N) (hf : Function.Injective f) :
    Function.Injective (map (E := E) f) := by
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := E) (f.restrictScalars k) hf

theorem map_surjective (f : M →ₗ[MonoidAlgebra k G] N) (hf : Function.Surjective f) :
    Function.Surjective (map (E := E) f) := by
  exact LinearMap.lTensor_surjective E hf

theorem map_exact (f : M →ₗ[MonoidAlgebra k G] N) (g : N →ₗ[MonoidAlgebra k G] P)
    (h : Function.Exact f g) : Function.Exact (map (E := E) f) (map (E := E) g) := by
  exact Module.Flat.lTensor_exact E (f := f.restrictScalars k) (g := g.restrictScalars k) h

def equiv (e : M ≃ₗ[MonoidAlgebra k G] N) :
    Extended (k := k) (G := G) (M := M) E ≃ₗ[MonoidAlgebra E G]
      Extended (k := k) (G := G) (M := N) E :=
  LinearEquiv.ofBijective (map (E := E) e.toLinearMap)
    ⟨map_injective _ e.injective, map_surjective _ e.surjective⟩

end Feit.ModularScalarExtension
