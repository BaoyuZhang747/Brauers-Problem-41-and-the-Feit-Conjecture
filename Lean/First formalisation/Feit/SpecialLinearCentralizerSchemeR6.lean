import Feit.SpecialLinearCentralizerHopfR6
import Feit.GeneralLinearCentralizerSchemeR6
import Feit.ImportedAlgebraicGeometryMorphismsClosedImmersionR6

/-! The literal determinant-one centralizer is represented by an affine group
scheme and its actual closed subgroup map into the GL cocharacter centralizer.
Its points are the original SL matrices, and its image is exactly determinant one. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearCentralizerSchemeR6
open SpecialLinearCentralizerCoordinateR6 SpecialLinearCentralizerHopfR6
open SpecialLinearWeightBlocksR6 GeneralLinearCentralizerDeterminantR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

abbrev specialGroup : Grp (Over (Spec (CommRingCat.of K))) :=
  (hopfSpec (CommRingCat.of K)).obj (op (CommHopfAlgCat.of K (SpecialRing K I w)))

def inclusion : specialGroup K I w ⟶ GeneralLinearCentralizerSchemeR6.centralizerGroup K I w :=
  (hopfSpec (CommRingCat.of K)).map (CommHopfAlgCat.ofHom (specialQuotientBialgHom K I w)).op

theorem inclusion_underlying : (inclusion K I w).hom.hom.left=
    Spec.map (CommRingCat.ofHom (specialQuotient K I w).toRingHom) := rfl

theorem inclusion_isClosedImmersion : IsClosedImmersion (inclusion K I w).hom.hom.left := by
  rw [inclusion_underlying]
  exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

def pointEquiv (A : CommAlgCat.{u} K) :
    ((algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X) ≃*
      specialCentralizer I w A :=
  letI : (algSpec (CommRingCat.of K)).Monoidal :=
    (braidedAlgSpec (R := CommRingCat.of K)).toMonoidal
  ((algSpec.fullyFaithful (R := CommRingCat.of K)).homMulEquiv
    (X := op A) (M := coordinateObject K I w)).symm.trans (pointMulEquiv K I w A)

def coordinatePullback (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X) :
    SpecialRing K I w →ₐ[K] A :=
  ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage f).unop.hom

theorem pointEquiv_apply (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X) :
    pointEquiv K I w A f=toSpecial K I w (coordinatePullback K I w A f) := rfl

theorem pointEquiv_entry (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X) (i j : I) :
    (pointEquiv K I w A f).val.val i j=coordinatePullback K I w A f
      (specialQuotient K I w (GeneralLinearCentralizerCoordinateR6.quotientMap K I w
        (GeneralLinearCoordinateAlgebraR6.entry K I i j))) := by
  rw [pointEquiv_apply,toSpecial_entry]

theorem pointEquiv_symm_underlying (A : CommAlgCat.{u} K) (g : specialCentralizer I w A) :
    ((pointEquiv K I w A).symm g).left=
      Spec.map (CommRingCat.ofHom (fromSpecial K I w g).toRingHom) := rfl

theorem coordinatePullback_comp (A B : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X) (g : A ⟶ B) :
    coordinatePullback K I w B ((algSpec (CommRingCat.of K)).map g.op ≫ f)=
      g.hom.comp (coordinatePullback K I w A f) := by
  unfold coordinatePullback
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  rfl

theorem pointEquiv_comp (A B : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X) (g : A ⟶ B) :
    pointEquiv K I w B ((algSpec (CommRingCat.of K)).map g.op ≫ f)=
      specialMap I w g.hom.toRingHom (pointEquiv K I w A f) := by
  rw [pointEquiv_apply,coordinatePullback_comp,toSpecial_comp,pointEquiv_apply]

theorem inclusion_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X) :
    GeneralLinearCentralizerSchemeR6.pointEquiv K I w A (f ≫ (inclusion K I w).hom.hom)=
      specialInclusion I w A (pointEquiv K I w A f) := by
  rw [GeneralLinearCentralizerSchemeR6.pointEquiv_apply,pointEquiv_apply]
  unfold GeneralLinearCentralizerSchemeR6.coordinatePullback
  change GeneralLinearCentralizerCoordinateR6.toCentralizer K I w
    (((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      (f ≫ (algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom (specialQuotient K I w)).op)).unop.hom)=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  apply Subtype.ext
  exact (toSpecial_toGL K I w (coordinatePullback K I w A f)).symm

theorem factors_iff_determinant (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (GeneralLinearCentralizerSchemeR6.centralizerGroup K I w).X) :
    (∃ g : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X,
      g ≫ (inclusion K I w).hom.hom=f) ↔
      determinant I w A (GeneralLinearCentralizerSchemeR6.pointEquiv K I w A f)=1 := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [inclusion_point]
    exact Units.ext (pointEquiv K I w A g).val.property
  · intro hf
    have hr : GeneralLinearCentralizerSchemeR6.pointEquiv K I w A f∈
        (specialInclusion I w A).range := by
      rw [← determinant_ker]
      exact hf
    obtain ⟨s,hs⟩ := hr
    refine ⟨(pointEquiv K I w A).symm s,?_⟩
    apply (GeneralLinearCentralizerSchemeR6.pointEquiv K I w A).injective
    rw [inclusion_point,MulEquiv.apply_symm_apply]
    exact hs

def blockPointEquiv (A : CommAlgCat.{u} K) :
    ((algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X) ≃*
      SpecialFactors I w A :=
  (pointEquiv K I w A).trans (blockEquiv I w A)

end Feit.SpecialLinearCentralizerSchemeR6
