import Feit.ImportedAlgebraicGeometryPullbacksR6

/-! An actual scalar-extension algebra isomorphism induces an isomorphism
from the literal affine scheme pullback, preserving its structural map.
No group structure is inferred merely from this underlying scheme result. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace Feit.ScalarExtensionSpecIsoR7
universe u
variable (F L R S : Type u) [CommRing F] [CommRing L] [CommRing R] [CommRing S]
  [Algebra F L] [Algebra F R] [Algebra L S]
  (E : L ⊗[F] R ≃ₐ[L] S)

def tensorSpecIso : Spec (CommRingCat.of (L ⊗[F] R)) ≅ Spec (CommRingCat.of S) :=
  Scheme.Spec.mapIso E.symm.toRingEquiv.toCommRingCatIso.op

theorem tensorSpecIso_hom : (tensorSpecIso F L R S E).hom=
    Spec.map (CommRingCat.ofHom E.symm.toRingHom) := rfl

theorem tensorSpecIso_over :
    (tensorSpecIso F L R S E).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L S))=
      Spec.map (CommRingCat.ofHom (algebraMap L (L ⊗[F] R))) := by
  rw [tensorSpecIso_hom,←Spec.map_comp,←CommRingCat.ofHom_comp]
  congr 1
  ext x
  exact E.symm.commutes x

def pullbackIso :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))
      (Spec.map (CommRingCat.ofHom (algebraMap F R))) ≅ Spec (CommRingCat.of S) :=
  pullbackSpecIso F L R ≪≫ tensorSpecIso F L R S E

theorem pullbackIso_over :
    (pullbackIso F L R S E).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L S))=
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap F L)))
        (Spec.map (CommRingCat.ofHom (algebraMap F R))) := by
  change ((pullbackSpecIso F L R).hom ≫ (tensorSpecIso F L R S E).hom) ≫ _=_
  rw [Category.assoc]
  rw [tensorSpecIso_over,pullbackSpecIso_hom_fst']

def pullbackOver : Over (Spec (CommRingCat.of L)) :=
  Over.mk (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap F L)))
    (Spec.map (CommRingCat.ofHom (algebraMap F R))))

def coordinateOver : Over (Spec (CommRingCat.of L)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L S)))

def overIso : pullbackOver F L R ≅ coordinateOver L S :=
  Over.isoMk (pullbackIso F L R S E) (pullbackIso_over F L R S E)

theorem overIso_underlying : (overIso F L R S E).hom.left=(pullbackIso F L R S E).hom := rfl

end Feit.ScalarExtensionSpecIsoR7
