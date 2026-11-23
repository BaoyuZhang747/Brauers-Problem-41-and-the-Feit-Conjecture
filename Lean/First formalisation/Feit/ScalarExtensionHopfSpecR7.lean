import Feit.ScalarExtensionSpecIsoR7
import Feit.ImportedAlgebraicGeometryGroupAffineR6

/-! Once the literal tensor bialgebra squares are proved, Hopf-Spec gives
an actual group-scheme isomorphism on the tensor coordinate scheme. This does
not by itself identify the independently chosen categorical pullback group law. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ScalarExtensionHopfSpecR7
universe u
variable (F L R S : Type u) [CommRing F] [CommRing L] [CommRing R] [CommRing S]
  [Algebra F L] [HopfAlgebra F R] [HopfAlgebra L S]
  (E : L ⊗[F] R ≃ₐc[L] S)

def tensorGroup : Grp (Over (Spec (CommRingCat.of L))) :=
  (hopfSpec (CommRingCat.of L)).obj (op (CommHopfAlgCat.of L (L ⊗[F] R)))

def targetGroup : Grp (Over (Spec (CommRingCat.of L))) :=
  (hopfSpec (CommRingCat.of L)).obj (op (CommHopfAlgCat.of L S))

def groupIso : tensorGroup F L R ≅ targetGroup L S :=
  (hopfSpec (CommRingCat.of L)).mapIso (CommHopfAlgCat.isoMk E.symm).op

theorem groupIso_underlying : (groupIso F L R S E).hom.hom.hom.left=
    Spec.map (CommRingCat.ofHom E.symm.toAlgEquiv.toRingHom) := rfl

theorem groupIso_tensorSpecIso : (groupIso F L R S E).hom.hom.hom.left=
    (ScalarExtensionSpecIsoR7.tensorSpecIso F L R S E.toAlgEquiv).hom := rfl

end Feit.ScalarExtensionHopfSpecR7
