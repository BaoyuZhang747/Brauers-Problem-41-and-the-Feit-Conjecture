import Feit.ScalarExtensionHopfSpecR7

/-! The canonical affine scalar-extension comparison is an actual isomorphism
of group objects for the categorical pullback group law. The multiplication
compatibility is the existing checked tensor-bialgebra comparison, not a
group structure transported through an arbitrary scheme isomorphism. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarExtensionHopfPullbackR7
universe u
variable (F L R : Type u) [CommRing F] [CommRing L] [CommRing R]
  [Algebra F L] [HopfAlgebra F R]

def pullbackGroup : Grp (Over (Spec (CommRingCat.of L))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp.obj
    ((hopfSpec (CommRingCat.of F)).obj (op (CommHopfAlgCat.of F R)))

def overIso : (pullbackGroup F L R).X ≅
    (ScalarExtensionHopfSpecR7.tensorGroup F L R).X :=
  (pullbackSymmetry .. ≪≫ pullbackSpecIso' F L R).asOver (Spec (CommRingCat.of L))

instance overIso_isMonHom : IsMonHom (overIso F L R).hom := by
  change IsMonHom ((pullbackSymmetry .. ≪≫ pullbackSpecIso' F L R).hom.asOver
    (Spec (CommRingCat.of L)))
  infer_instance

def groupIso : pullbackGroup F L R ≅ ScalarExtensionHopfSpecR7.tensorGroup F L R :=
  Grp.mkIso' (overIso F L R)

theorem groupIso_underlying : (groupIso F L R).hom.hom.hom.left=
    (pullbackSymmetry ..).hom ≫ (pullbackSpecIso F L R).hom := rfl

theorem groupIso_projection : (groupIso F L R).hom.hom.hom.left ≫
    (ScalarExtensionHopfSpecR7.tensorGroup F L R).X.hom=
      pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap F R)))
        (Spec.map (CommRingCat.ofHom (algebraMap F L))) :=
  (groupIso F L R).hom.hom.hom.w

end Feit.ScalarExtensionHopfPullbackR7
