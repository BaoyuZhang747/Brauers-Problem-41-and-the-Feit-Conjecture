import Feit.GeneralLinearBlockProductRepresentableR6
import Feit.GeneralLinearCentralizerSchemeR6

/-! The natural literal block equivalence gives an actual affine group-scheme
isomorphism. The target uses the genuine categorical product of the block GL
coordinate objects; its underlying scheme is the product of their Spec schemes.
No reductivity or Levi assertion is introduced. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearCentralizerProductSchemeR6
open WeightedZeroGradeBlocksR3 (Weight Fiber)
open GeneralLinearWeightBlocksR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

def matrixPointsIso : GeneralLinearCentralizerHopfR6.points K I w ≅
    GeneralLinearBlockProductRepresentableR6.points K I w :=
  NatIso.ofComponents (fun A => (centralizerEquiv I w A.unop.unop).toMonCatIso)
    (fun f => MonCat.hom_ext (MonoidHom.ext (fun g =>
      centralizerEquiv_natural I w f.unop.unop.hom.toRingHom g)))

def representedPointsIso :
    yonedaMon.obj (Mon.mk (GeneralLinearCentralizerHopfR6.coordinateObject K I w)) ≅
      yonedaMon.obj (Mon.mk (GeneralLinearBlockProductRepresentableR6.coordinateObject K I w)) :=
  yonedaMonObjIsoOfRepresentableBy (GeneralLinearCentralizerHopfR6.coordinateObject K I w)
      (GeneralLinearCentralizerHopfR6.points K I w) (GeneralLinearCentralizerHopfR6.represented K I w) ≪≫
    matrixPointsIso K I w ≪≫
    (yonedaMonObjIsoOfRepresentableBy (GeneralLinearBlockProductRepresentableR6.coordinateObject K I w)
      (GeneralLinearBlockProductRepresentableR6.points K I w)
      (GeneralLinearBlockProductRepresentableR6.represented K I w)).symm

def coordinateMonIso : Mon.mk (GeneralLinearCentralizerHopfR6.coordinateObject K I w) ≅
    Mon.mk (GeneralLinearBlockProductRepresentableR6.coordinateObject K I w) :=
  yonedaMonFullyFaithful.preimageIso (representedPointsIso K I w)

def coordinateGroupIso : Grp.mk (GeneralLinearCentralizerHopfR6.coordinateObject K I w) ≅
    Grp.mk (GeneralLinearBlockProductRepresentableR6.coordinateObject K I w) :=
  (Grp.fullyFaithfulForget₂Mon ((CommAlgCat.{u} K)ᵒᵖ)).preimageIso (coordinateMonIso K I w)

theorem coordinateGroupIso_point (A : CommAlgCat.{u} K)
    (f : op A ⟶ GeneralLinearCentralizerHopfR6.coordinateObject K I w) :
    GeneralLinearBlockProductRepresentableR6.pointMulEquiv K I w A
      (f ≫ (coordinateGroupIso K I w).hom.hom.hom)=
      centralizerEquiv I w A (GeneralLinearCentralizerHopfR6.pointMulEquiv K I w A f) := by
  have h := congrArg (fun α => ((α.app (op (op A))).hom f))
    (yonedaMonFullyFaithful.map_preimage (representedPointsIso K I w).hom)
  change (f ≫ (coordinateGroupIso K I w).hom.hom.hom)=
    (GeneralLinearBlockProductRepresentableR6.pointMulEquiv K I w A).symm
      (centralizerEquiv I w A (GeneralLinearCentralizerHopfR6.pointMulEquiv K I w A f)) at h
  rw [h,MulEquiv.apply_symm_apply]

local instance specMonoidal : (algSpec (CommRingCat.of K)).Monoidal :=
  (braidedAlgSpec (R := CommRingCat.of K)).toMonoidal

abbrev blockProductGroup : Grp (Over (Spec (CommRingCat.of K))) :=
  ((algSpec (CommRingCat.of K)).mapGrp).obj
    (Grp.mk (GeneralLinearBlockProductRepresentableR6.coordinateObject K I w))

def centralizerProductIso : GeneralLinearCentralizerSchemeR6.centralizerGroup K I w ≅
    blockProductGroup K I w :=
  ((algSpec (CommRingCat.of K)).mapGrp).mapIso (coordinateGroupIso K I w)

/-- The target's underlying scheme is the categorical product of the actual
block GL schemes, not merely a scheme with an assumed product-point formula. -/
def underlyingProductIso : (blockProductGroup K I w).X ≅
    ∏ᶜ (fun a : Weight w => (GeneralLinearAffineGroupR6.generalLinearGroup K (Fiber w a)).X) :=
  asIso (piComparison (algSpec (CommRingCat.of K))
    (GeneralLinearBlockProductRepresentableR6.blockObject K I w))

theorem underlyingProductIso_projection (a : Weight w) :
    (underlyingProductIso K I w).hom ≫
      Pi.π (fun b : Weight w => (GeneralLinearAffineGroupR6.generalLinearGroup K (Fiber w b)).X) a=
    (algSpec (CommRingCat.of K)).map
      (Pi.π (GeneralLinearBlockProductRepresentableR6.blockObject K I w) a) :=
  piComparison_comp_π (algSpec (CommRingCat.of K))
    (GeneralLinearBlockProductRepresentableR6.blockObject K I w) a

def productPointEquiv (A : CommAlgCat.{u} K) :
    ((algSpec (CommRingCat.of K)).obj (op A) ⟶ (blockProductGroup K I w).X) ≃* Factors I w A :=
  letI : (algSpec (CommRingCat.of K)).Monoidal :=
    (braidedAlgSpec (R := CommRingCat.of K)).toMonoidal
  ((algSpec.fullyFaithful (R := CommRingCat.of K)).homMulEquiv
    (X := op A) (M := GeneralLinearBlockProductRepresentableR6.coordinateObject K I w)).symm.trans
    (GeneralLinearBlockProductRepresentableR6.pointMulEquiv K I w A)

theorem centralizerProductIso_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (GeneralLinearCentralizerSchemeR6.centralizerGroup K I w).X) :
    productPointEquiv K I w A (f ≫ (centralizerProductIso K I w).hom.hom.hom)=
      centralizerEquiv I w A (GeneralLinearCentralizerSchemeR6.pointEquiv K I w A f) := by
  change GeneralLinearBlockProductRepresentableR6.pointMulEquiv K I w A
    ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      (f ≫ (algSpec (CommRingCat.of K)).map (coordinateGroupIso K I w).hom.hom.hom))=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  exact coordinateGroupIso_point K I w A _

theorem centralizerProductIso_entry (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (GeneralLinearCentralizerSchemeR6.centralizerGroup K I w).X)
    (a : Weight w) (i j : Fiber w a) :
    (productPointEquiv K I w A (f ≫ (centralizerProductIso K I w).hom.hom.hom) a).val i j=
      (GeneralLinearCentralizerSchemeR6.pointEquiv K I w A f).val.val i.val j.val := by
  rw [centralizerProductIso_point]
  exact centralizerEquiv_entry I w A _ a i j

end Feit.GeneralLinearCentralizerProductSchemeR6
