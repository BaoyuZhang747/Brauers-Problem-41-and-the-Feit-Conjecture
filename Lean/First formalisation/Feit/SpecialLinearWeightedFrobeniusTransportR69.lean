import Feit.SpecialLinearWeightedFrobeniusR69
import Feit.SpecialLinearWeightedGroupBaseChangeR69
import Feit.ScalarExtensionCoordinateNaturalityR7

/-! Transport the literal finite weighted Frobenius through the accepted
categorical base-change group isomorphism. The resulting endomorphism is over
L; its all-test matrix formula uses the F-linear Frobenius only as a ring map.
No finite-model Domain, commuting square or original conclusion is an input.
The original positive-word identities and selected application remain separate. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearWeightedFrobeniusTransportR69
open SpecialLinearCentralizerCoordinateR6 SpecialLinearCentralizerSchemeR6
open SpecialLinearWeightBlocksR6 ScalarExtensionPullbackNaturalityR7

attribute [local instance]
  SpecialLinearWeightedGroupBaseChangeR69.sourceCommRing
  SpecialLinearWeightedGroupBaseChangeR69.sourceHopf
  SpecialLinearWeightedGroupBaseChangeR69.targetCommRing
  SpecialLinearWeightedGroupBaseChangeR69.targetHopf
  SpecialLinearWeightedGroupBaseChangeR69.tensorHopf
  SpecialLinearWeightedGroupBaseChangeR69.targetTower
  SpecialLinearWeightedBaseChangeR69.baseCommRing

variable (F L I : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
  [Fintype I] [DecidableEq I] (w : I → ℤ)
local notation "R" => SpecialRing F I w
local notation "S" => SpecialRing L I w
local notation "E" => SpecialLinearWeightedBaseChangeR69.equiv I F L w
local notation "P" => FiniteField.frobeniusAlgHom F R
local notation "T" => tensorMap F L R R P

/-- The coordinate map fixes L and applies finite Frobenius in the R factor. -/
def coordinateMap : S →ₐ[L] S :=
  (E).toAlgHom.comp ((T).comp (E).symm.toAlgHom)

/-- The literal coordinate square, with the contravariant comparison oriented
by the SAME E and its inverse. -/
theorem coordinate_square :
    (E).toAlgHom.comp T = (coordinateMap F L I w).comp (E).toAlgHom := by
  apply AlgHom.ext
  intro z
  change E (T z) = E (T ((E).symm (E z)))
  rw [AlgEquiv.symm_apply_apply]

private theorem restriction_square (A : Type) [CommRing A]
    [Algebra L A] [Algebra F A] [IsScalarTower F L A] (f : S →ₐ[L] A) :
    SpecialLinearWeightedBaseChangeR69.restrict I F L w A
        ((f.comp (coordinateMap F L I w)).comp (E).toAlgHom) =
      (SpecialLinearWeightedBaseChangeR69.restrict I F L w A
        (f.comp (E).toAlgHom)).comp P := by
  ext r
  change f (E (T ((E).symm (E (1 ⊗ₜ[F] r))))) = f (E (1 ⊗ₜ[F] P r))
  rw [AlgEquiv.symm_apply_apply, tensorMap_right]

/-- Every compatible scalar tower has the SAME matrix formula. No L-linearity
of the finite-field Frobenius is asserted. -/
theorem coordinateMap_points (A : Type) [CommRing A]
    [Algebra L A] [Algebra F A] [IsScalarTower F L A] (f : S →ₐ[L] A) :
    toSpecial L I w (f.comp (coordinateMap F L I w)) =
      specialMap I w (FiniteField.frobeniusAlgHom F A).toRingHom
        (toSpecial L I w f) := by
  let fR := SpecialLinearWeightedBaseChangeR69.restrict I F L w A
    (f.comp (E).toAlgHom)
  have hp : fR.comp P = (FiniteField.frobeniusAlgHom F A).comp fR := by
    ext r
    change fR (r ^ Fintype.card F) = (fR r) ^ Fintype.card F
    exact map_pow fR r (Fintype.card F)
  calc
    toSpecial L I w (f.comp (coordinateMap F L I w)) =
        toSpecial F I w (SpecialLinearWeightedBaseChangeR69.restrict I F L w A
          ((f.comp (coordinateMap F L I w)).comp (E).toAlgHom)) :=
      (SpecialLinearWeightedBaseChangeR69.points_diagram I F L w A
        (f.comp (coordinateMap F L I w))).symm
    _ = toSpecial F I w (fR.comp P) :=
      congrArg (toSpecial F I w) (restriction_square F L I w A f)
    _ = toSpecial F I w ((FiniteField.frobeniusAlgHom F A).comp fR) :=
      congrArg (toSpecial F I w) hp
    _ = specialMap I w (FiniteField.frobeniusAlgHom F A).toRingHom
        (toSpecial F I w fR) :=
      toSpecial_comp F I w fR (FiniteField.frobeniusAlgHom F A)
    _ = specialMap I w (FiniteField.frobeniusAlgHom F A).toRingHom
        (toSpecial L I w f) :=
      congrArg (specialMap I w (FiniteField.frobeniusAlgHom F A).toRingHom)
        (SpecialLinearWeightedBaseChangeR69.points_diagram I F L w A f)

/-- The actual categorical transport of the accepted finite Frobenius. -/
def transportedFrobenius : End (specialGroup L I w) :=
  (SpecialLinearWeightedGroupBaseChangeR69.groupIso I F L w).inv ≫
    ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp).map
      (SpecialLinearWeightedFrobeniusR69.frobenius F I w) ≫
    (SpecialLinearWeightedGroupBaseChangeR69.groupIso I F L w).hom

private theorem finite_underlying :
    (SpecialLinearWeightedFrobeniusR69.frobenius F I w).hom.hom =
      overMap F R R P := by
  simpa only [overMap, Category.id_comp, Category.comp_id] using
    SpecialLinearWeightedFrobeniusR69.frobenius_all_test F I w
      (CommAlgCat.of F R) (𝟙 _)

private theorem comparison_over :
    (SpecialLinearWeightedGroupBaseChangeR69.groupIso I F L w).hom.hom.hom =
      (overIso F L R).hom ≫ overMap L S (L ⊗[F] R) (E).symm.toAlgHom := by
  apply Over.OverMorphism.ext
  exact SpecialLinearWeightedGroupBaseChangeR69.groupIso_underlying I F L w

/-- The actual transported endomorphism is Spec of the proved coordinate map. -/
theorem transported_underlying :
    (transportedFrobenius F L I w).hom.hom =
      overMap L S S (coordinateMap F L I w) := by
  let e := SpecialLinearWeightedGroupBaseChangeR69.groupIso I F L w
  let BC := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))
  have hc : BC.map (SpecialLinearWeightedFrobeniusR69.frobenius F I w).hom.hom ≫
        e.hom.hom.hom = e.hom.hom.hom ≫ overMap L S S (coordinateMap F L I w) := by
    rw [finite_underlying, comparison_over]
    simpa only [Category.assoc] using
      ScalarExtensionCoordinateNaturalityR7.comparison_natural F L R R S S
        P E E (coordinateMap F L I w) (coordinate_square F L I w)
  have he : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 (specialGroup L I w).X :=
    congrArg (fun h : End (specialGroup L I w) => h.hom.hom) e.inv_hom_id
  change e.inv.hom.hom ≫ (BC.map
    (SpecialLinearWeightedFrobeniusR69.frobenius F I w).hom.hom ≫ e.hom.hom.hom) = _
  exact (congrArg (fun h => e.inv.hom.hom ≫ h) hc).trans (by
    rw [← Category.assoc, he, Category.id_comp])

/-- The matrix formula on every L-test algebra, with its canonical restricted
F-algebra. This is not merely a statement about field-valued points. -/
theorem transported_point (A : CommAlgCat L)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (specialGroup L I w).X) :
    letI : Algebra F A := ((algebraMap L A).comp (algebraMap F L)).toAlgebra
    pointEquiv L I w A (x ≫ (transportedFrobenius F L I w).hom.hom) =
      specialMap I w (FiniteField.frobeniusAlgHom F A).toRingHom
        (pointEquiv L I w A x) := by
  letI : Algebra F A := ((algebraMap L A).comp (algebraMap F L)).toAlgebra
  letI : IsScalarTower F L A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [transported_underlying, pointEquiv_apply, pointEquiv_apply]
  unfold coordinatePullback overMap
  rw [Functor.FullyFaithful.preimage_comp, Functor.FullyFaithful.preimage_map]
  exact coordinateMap_points F L I w A _

end Feit.SpecialLinearWeightedFrobeniusTransportR69
