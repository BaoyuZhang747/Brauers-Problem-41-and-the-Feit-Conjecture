import Feit.ScalarExtensionHopfPullbackR7

/-! Naturality of the actual affine pullback/tensor comparison. This is the
literal categorical pullback map for every algebra homomorphism, not a
comparison premise supplied to an original lower-subgroup instance. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarExtensionPullbackNaturalityR7
universe u
variable (F L R S : Type u) [CommRing F] [CommRing L] [CommRing R] [CommRing S]
  [Algebra F L] [Algebra F R] [Algebra F S]

def tensorMap (f : R →ₐ[F] S) : L ⊗[F] R →ₐ[L] L ⊗[F] S :=
  AlgHom.liftEquiv F L R (L ⊗[F] S)
    ((Algebra.TensorProduct.includeRight : S →ₐ[F] L ⊗[F] S).comp f)

theorem tensorMap_right (f : R →ₐ[F] S) (r : R) :
    tensorMap F L R S f (1 ⊗ₜ[F] r)=1 ⊗ₜ[F] f r := by
  simp [tensorMap,AlgHom.liftEquiv]

def overMap (f : R →ₐ[F] S) :
    (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F S)) ⟶
      (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F R)) :=
  (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom f).op

def overIso :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).obj
      ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F R))) ≅
    (algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of L (L ⊗[F] R))) :=
  (pullbackSymmetry .. ≪≫ pullbackSpecIso' F L R).asOver (Spec (CommRingCat.of L))

theorem overIso_inv_natural (f : R →ₐ[F] S) :
    (overIso F L S).inv ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).map (overMap F R S f)=
    overMap L (L ⊗[F] R) (L ⊗[F] S) (tensorMap F L R S f) ≫ (overIso F L R).inv := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Over.comp_left,Over.pullback_map_left,Category.assoc,pullback.lift_fst]
    change ((pullbackSpecIso F L S).inv ≫ (pullbackSymmetry ..).inv) ≫
      (pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom f.toRingHom))=
      (Spec.map (CommRingCat.ofHom (tensorMap F L R S f).toRingHom) ≫
        ((pullbackSpecIso F L R).inv ≫ (pullbackSymmetry ..).inv)) ≫ pullback.fst _ _
    simp only [Category.assoc,pullbackSymmetry_inv_comp_fst,pullbackSymmetry_inv_comp_fst_assoc,pullbackSpecIso_inv_snd_assoc,
      pullbackSpecIso_inv_snd]
    rw [←Spec.map_comp,←Spec.map_comp,←CommRingCat.ofHom_comp,←CommRingCat.ofHom_comp]
    congr 1
    ext r
    exact (tensorMap_right F L R S f r).symm
  · simp only [Over.comp_left,Over.pullback_map_left,Category.assoc,pullback.lift_snd]
    change ((pullbackSpecIso F L S).inv ≫ (pullbackSymmetry ..).inv) ≫ pullback.snd _ _=
      (Spec.map (CommRingCat.ofHom (tensorMap F L R S f).toRingHom) ≫
        ((pullbackSpecIso F L R).inv ≫ (pullbackSymmetry ..).inv)) ≫ pullback.snd _ _
    simp only [Category.assoc,pullbackSymmetry_inv_comp_snd,pullbackSpecIso_inv_fst]
    rw [←Spec.map_comp,←CommRingCat.ofHom_comp]
    congr 1
    ext l
    exact ((tensorMap F L R S f).commutes l).symm

theorem overIso_hom_natural (f : R →ₐ[F] S) :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).map (overMap F R S f) ≫
      (overIso F L R).hom=
    (overIso F L S).hom ≫ overMap L (L ⊗[F] R) (L ⊗[F] S) (tensorMap F L R S f) := by
  rw [←cancel_epi (overIso F L S).inv]
  simp only [←Category.assoc,Iso.inv_hom_id,Category.id_comp]
  rw [overIso_inv_natural]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

end Feit.ScalarExtensionPullbackNaturalityR7
