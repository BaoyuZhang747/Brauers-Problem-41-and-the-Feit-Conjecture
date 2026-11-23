import Feit.ScalarExtensionPullbackNaturalityR7

/-! A genuine commuting coordinate square induces the literal commuting
affine base-change square. This reusable transport is contravariant and
retains the categorical pullback maps. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarExtensionCoordinateNaturalityR7
open ScalarExtensionPullbackNaturalityR7
universe u
variable (F L R S A B : Type u) [CommRing F] [CommRing L] [CommRing R] [CommRing S]
  [CommRing A] [CommRing B] [Algebra F L] [Algebra F R] [Algebra F S]
  [Algebra L A] [Algebra L B]

theorem inverse_coordinate_square (f : R →ₐ[F] S)
    (eR : L ⊗[F] R ≃ₐ[L] A) (eS : L ⊗[F] S ≃ₐ[L] B) (g : A →ₐ[L] B)
    (hsquare : eS.toAlgHom.comp (tensorMap F L R S f)=g.comp eR.toAlgHom) :
    (tensorMap F L R S f).comp eR.symm.toAlgHom=eS.symm.toAlgHom.comp g := by
  ext x
  apply eS.injective
  have ht := AlgHom.congr_fun hsquare (eR.symm x)
  simpa only [AlgHom.comp_apply,AlgEquiv.coe_algHom,AlgEquiv.apply_symm_apply] using ht

theorem comparison_natural (f : R →ₐ[F] S)
    (eR : L ⊗[F] R ≃ₐ[L] A) (eS : L ⊗[F] S ≃ₐ[L] B) (g : A →ₐ[L] B)
    (hsquare : eS.toAlgHom.comp (tensorMap F L R S f)=g.comp eR.toAlgHom) :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).map (overMap F R S f) ≫
        (overIso F L R).hom ≫ overMap L A (L ⊗[F] R) eR.symm.toAlgHom=
      (overIso F L S).hom ≫ overMap L B (L ⊗[F] S) eS.symm.toAlgHom ≫ overMap L A B g := by
  rw [←Category.assoc,overIso_hom_natural,Category.assoc]
  congr 1
  change (algSpec (CommRingCat.of L)).map (CommAlgCat.ofHom (tensorMap F L R S f)).op ≫
      (algSpec (CommRingCat.of L)).map (CommAlgCat.ofHom eR.symm.toAlgHom).op=
    (algSpec (CommRingCat.of L)).map (CommAlgCat.ofHom eS.symm.toAlgHom).op ≫
      (algSpec (CommRingCat.of L)).map (CommAlgCat.ofHom g).op
  rw [←Functor.map_comp,←Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  exact inverse_coordinate_square F L R S A B f eR eS g hsquare

end Feit.ScalarExtensionCoordinateNaturalityR7
