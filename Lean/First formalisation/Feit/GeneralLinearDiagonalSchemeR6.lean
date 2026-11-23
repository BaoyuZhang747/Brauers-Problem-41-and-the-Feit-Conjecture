import Feit.GeneralLinearAffineGroupR6
import Feit.GeneralLinearDiagonalHopfR6
import Feit.ScalarLabelSchemeCocharacterR6

/-! The actual diagonal group-scheme map and its composite with the integer
weight cocharacter. The associated universal matrix point is the literal
Laurent diagonal matrix; no Levi or geometric parameter comparison is assumed. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical BigOperators CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearDiagonalSchemeR6
open GeneralLinearCoordinateAlgebraR6 GeneralLinearRepresentableHopfR6
open GeneralLinearAffineGroupR6 GeneralLinearDiagonalHopfR6
open IntegerWeightHopfCoordinatesR6 IntegerWeightSchemeCocharacterR6

universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]

def diagonalEmbedding : diagonalGroup K I ⟶ generalLinearGroup K I :=
  (hopfSpec (CommRingCat.of K)).map
    (CommHopfAlgCat.ofHom (diagonalBialgHom K I)).op

def generalLinearCocharacter (w : I → ℤ) :
    multiplicativeGroup K ⟶ generalLinearGroup K I :=
  (hopfSpec (CommRingCat.of K)).map
    (CommHopfAlgCat.ofHom ((pullback K I w).comp (diagonalBialgHom K I))).op

theorem generalLinearCocharacter_eq_comp (w : I → ℤ) :
    generalLinearCocharacter K I w=cocharacter K I w ≫ diagonalEmbedding K I := by
  exact (hopfSpec (CommRingCat.of K)).map_comp
    (CommHopfAlgCat.ofHom (pullback K I w)).op
    (CommHopfAlgCat.ofHom (diagonalBialgHom K I)).op

theorem composed_pullback_eq (w : I → ℤ) :
    (pullback K I w).toAlgHom.comp (diagonalPullback K I)=
      fromMatrix K I (IntegerWeightCocharacterLaurentR3.coordinates K w) := by
  rw [diagonalPullback,← fromMatrix_map]
  congr 1
  exact map_diagonalCoordinates K I w

theorem generalLinearCocharacter_underlying (w : I → ℤ) :
    (generalLinearCocharacter K I w).hom.hom.left=
      Spec.map (CommRingCat.ofHom
        (fromMatrix K I (IntegerWeightCocharacterLaurentR3.coordinates K w)).toRingHom) := by
  change Spec.map (CommRingCat.ofHom
    ((pullback K I w).toAlgHom.comp (diagonalPullback K I)).toRingHom)=_
  rw [composed_pullback_eq]

theorem generalLinearCocharacter_point (w : I → ℤ) :
    pointEquiv K I (CommAlgCat.of K (LaurentPolynomial K))
      (generalLinearCocharacter K I w).hom.hom=
        IntegerWeightCocharacterLaurentR3.coordinates K w := by
  rw [pointEquiv_apply]
  change toMatrix K I
    (((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      ((algSpec (CommRingCat.of K)).map
        (CommAlgCat.ofHom ((pullback K I w).toAlgHom.comp (diagonalPullback K I))).op)).unop.hom)=_
  rw [Functor.FullyFaithful.preimage_map]
  change toMatrix K I ((pullback K I w).toAlgHom.comp (diagonalPullback K I))=_
  rw [composed_pullback_eq,toMatrix_fromMatrix]

theorem generalLinearCocharacter_determinant (w : I → ℤ) (hw : ∑ i,w i=0) :
    Matrix.det (pointEquiv K I (CommAlgCat.of K (LaurentPolynomial K))
      (generalLinearCocharacter K I w).hom.hom).val=1 := by
  rw [generalLinearCocharacter_point]
  exact IntegerWeightCocharacterLaurentR3.determinant_coordinates_eq_one K w hw

theorem generalLinearCocharacter_injective : Function.Injective (generalLinearCocharacter K I) := by
  intro w v h
  have hm := congrArg (fun f : multiplicativeGroup K ⟶ generalLinearGroup K I =>
    pointEquiv K I (CommAlgCat.of K (LaurentPolynomial K)) f.hom.hom) h
  rw [generalLinearCocharacter_point,generalLinearCocharacter_point] at hm
  funext i
  have he := congrArg (fun g : Matrix.GeneralLinearGroup I (LaurentPolynomial K) => g.val i i) hm
  simp only [IntegerWeightCocharacterLaurentR3.coordinates_matrix,Matrix.diagonal_apply_eq] at he
  have hd := congrArg LaurentPolynomial.degree he
  simpa only [LaurentPolynomial.degree_T,WithBot.coe_inj] using hd

end Feit.GeneralLinearDiagonalSchemeR6

namespace Feit.ScalarLabelGeneralLinearCocharacterR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelProjectiveCocharacterR6 ScalarLabelSchemeCocharacterR6
open IntegerWeightSchemeCocharacterR6 IntegerWeightLaurentCentralizerR6
open GeneralLinearAffineGroupR6 GeneralLinearDiagonalSchemeR6
open FullProjectiveCentralizerR6 WeightedScalarStabilizerR6
universe u
variable (L : Type u) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n)

def sourceGeneralLinearCocharacter (x : Lˣ) :
    multiplicativeGroup L ⟶ generalLinearGroup L (Index L phi d n lam) :=
  generalLinearCocharacter L _ (sourceWeights L phi d n lam x)

theorem source_eq_comp (x : Lˣ) :
    sourceGeneralLinearCocharacter L phi d n lam x=
      sourceCocharacter L phi d n lam x ≫ diagonalEmbedding L (Index L phi d n lam) :=
  generalLinearCocharacter_eq_comp L _ _

theorem source_matrix_point (x : Lˣ) :
    pointEquiv L (Index L phi d n lam) (CommAlgCat.of L (LaurentPolynomial L))
      (sourceGeneralLinearCocharacter L phi d n lam x).hom.hom=
        IntegerWeightCocharacterLaurentR3.coordinates L (sourceWeights L phi d n lam x) :=
  generalLinearCocharacter_point L _ _

theorem source_determinant_one (x : Lˣ) :
    Matrix.det (pointEquiv L (Index L phi d n lam) (CommAlgCat.of L (LaurentPolynomial L))
      (sourceGeneralLinearCocharacter L phi d n lam x).hom.hom).val=1 :=
  generalLinearCocharacter_determinant L _ _ (source_weights_sum L phi d n lam x)

theorem source_fullCentralizer_commutes (x : Lˣ)
    (g : fullCentralizer L (Index L phi d n lam) (matrix L phi d n lam)) :
    constantUnits L g.val *
      pointEquiv L (Index L phi d n lam) (CommAlgCat.of L (LaurentPolynomial L))
        (sourceGeneralLinearCocharacter L phi d n lam x).hom.hom=
      pointEquiv L (Index L phi d n lam) (CommAlgCat.of L (LaurentPolynomial L))
        (sourceGeneralLinearCocharacter L phi d n lam x).hom.hom * constantUnits L g.val := by
  rw [source_matrix_point]
  exact (units_commutes_iff L _ g.val).mpr
    (source_fullCentralizer_le L phi d n lam x g.property)

theorem source_ne_constant_weight_cocharacter (x y : Lˣ)
    (hx : weight L phi d n lam x≠0) (hy : weight L phi d n lam y≠0)
    (hxy : x⁻¹*y∉stabilizer (weight L phi d n lam)) (c : ℤ) :
    sourceGeneralLinearCocharacter L phi d n lam x≠
      generalLinearCocharacter L (Index L phi d n lam) (fun _ => c) := by
  intro h
  have hw := generalLinearCocharacter_injective L (Index L phi d n lam) h
  apply ScalarLabelSchemeCocharacterR6.source_ne_constant_weight_cocharacter
    L phi d n lam x y hx hy hxy c
  change cocharacter L _ (sourceWeights L phi d n lam x)=cocharacter L _ (fun _ => c)
  rw [hw]

end Feit.ScalarLabelGeneralLinearCocharacterR6
