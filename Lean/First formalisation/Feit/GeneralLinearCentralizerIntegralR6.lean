import Feit.GeneralLinearCentralizerLocalizationR6
import Feit.GeneralLinearCentralizerSchemeR6
import Feit.GeneralLinearSchemeIntegralR6

/-! The existing quotient coordinate algebra of the universal Laurent centralizer
is explicitly isomorphic to the determinant localization on its within-block
variables. Hence this same affine group scheme is integral and connected over an
integral-domain base. No reductivity or Levi statement is inferred. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearCentralizerIntegralR6
open GeneralLinearCentralizerCoordinateR6 GeneralLinearCentralizerSchemeR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

def localizationMap : CentralizerRing K I w →ₐ[K]
    GeneralLinearCentralizerLocalizationR6.CoordinateRing K I w :=
  fromCentralizer K I w
    (GeneralLinearCentralizerLocalizationR6.toCentralizer K I w (AlgHom.id K _))

def quotientProjection : GeneralLinearCentralizerLocalizationR6.CoordinateRing K I w →ₐ[K]
    CentralizerRing K I w :=
  GeneralLinearCentralizerLocalizationR6.fromCentralizer K I w
    (toCentralizer K I w (AlgHom.id K _))

theorem localizationMap_entry (i j : I) :
    localizationMap K I w (quotientMap K I w
      (GeneralLinearCoordinateAlgebraR6.entry K I i j))=
        GeneralLinearCentralizerLocalizationR6.entry K I w i j := by
  rw [localizationMap,fromCentralizer_entry,
    GeneralLinearCentralizerLocalizationR6.toCentralizer_entry]
  rfl

theorem quotientProjection_entry (i j : I) :
    quotientProjection K I w (GeneralLinearCentralizerLocalizationR6.entry K I w i j)=
      quotientMap K I w (GeneralLinearCoordinateAlgebraR6.entry K I i j) := by
  rw [quotientProjection,GeneralLinearCentralizerLocalizationR6.fromCentralizer_entry,
    toCentralizer_entry]
  rfl

theorem quotientProjection_localizationMap :
    (quotientProjection K I w).comp (localizationMap K I w)=AlgHom.id K _ := by
  apply (coordinateEquiv K I w).injective
  change toCentralizer K I w ((quotientProjection K I w).comp (localizationMap K I w))=
    toCentralizer K I w (AlgHom.id K _)
  rw [toCentralizer_comp,localizationMap,toCentralizer_fromCentralizer,
    ← GeneralLinearCentralizerLocalizationR6.toCentralizer_comp,AlgHom.comp_id]
  exact GeneralLinearCentralizerLocalizationR6.toCentralizer_fromCentralizer K I w _

theorem localizationMap_quotientProjection :
    (localizationMap K I w).comp (quotientProjection K I w)=AlgHom.id K _ := by
  apply (GeneralLinearCentralizerLocalizationR6.coordinateEquiv K I w).injective
  change GeneralLinearCentralizerLocalizationR6.toCentralizer K I w
      ((localizationMap K I w).comp (quotientProjection K I w))=
    GeneralLinearCentralizerLocalizationR6.toCentralizer K I w (AlgHom.id K _)
  rw [GeneralLinearCentralizerLocalizationR6.toCentralizer_comp,quotientProjection,
    GeneralLinearCentralizerLocalizationR6.toCentralizer_fromCentralizer,
    ← toCentralizer_comp,AlgHom.comp_id]
  exact toCentralizer_fromCentralizer K I w _

def localizationEquiv : CentralizerRing K I w ≃ₐ[K]
    GeneralLinearCentralizerLocalizationR6.CoordinateRing K I w :=
  AlgEquiv.ofAlgHom (localizationMap K I w) (quotientProjection K I w)
    (localizationMap_quotientProjection K I w) (quotientProjection_localizationMap K I w)

instance centralizerCoordinateDomain [IsDomain K] : IsDomain (CentralizerRing K I w) :=
  MulEquiv.isDomain (GeneralLinearCentralizerLocalizationR6.CoordinateRing K I w)
    (localizationEquiv K I w).toMulEquiv

theorem centralizer_isIntegral [IsDomain K] :
    IsIntegral (centralizerGroup K I w).X.left := by
  change IsIntegral (Spec (CommRingCat.of (CentralizerRing K I w)))
  infer_instance

theorem centralizer_irreducible [IsDomain K] :
    IrreducibleSpace (centralizerGroup K I w).X.left := by
  let := centralizer_isIntegral K I w
  infer_instance

theorem centralizer_connected [IsDomain K] :
    ConnectedSpace (centralizerGroup K I w).X.left := by
  let := centralizer_irreducible K I w
  infer_instance

end Feit.GeneralLinearCentralizerIntegralR6
