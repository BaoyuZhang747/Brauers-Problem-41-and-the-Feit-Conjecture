import Feit.SpecialLinearAmbientCoordinateR6
import Feit.SpecialLinearLaurentCentralizerR6
import Feit.IntegerWeightHopfCoordinatesR6

/-! Balanced integer weights define an actual Hopf map from the ambient SL
coordinate ring to Laurent polynomials. The universal SL point is the literal
integer-weight diagonal matrix, not a supplied cocharacter premise. -/

noncomputable section
open scoped Classical BigOperators TensorProduct
open Bialgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SpecialLinearCocharacterHopfR6
open SpecialLinearCentralizerCoordinateR6 SpecialLinearCentralizerHopfR6
open SpecialLinearWeightBlocksR6 SpecialLinearWeightProperR6
open GeneralLinearCentralizerCoordinateR6

universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (hw : ∑i,w i=0)

local instance specialCommRing : CommRing (SpecialRing K I (fun _ => 0)) := inferInstance
local instance specialAlgebra : Algebra K (SpecialRing K I (fun _ => 0)) := inferInstance

def cocharacterPullback : SpecialRing K I (fun _ => 0) →ₐ[K] LaurentPolynomial K :=
  fromSpecial K I (fun _ => 0) ((zeroEquiv I (LaurentPolynomial K)).symm
    (SpecialLinearLaurentCentralizerR6.coordinates I w K hw))

theorem cocharacterPullback_entry (i j : I) :
    cocharacterPullback K I w hw (specialQuotient K I (fun _ => 0)
      (quotientMap K I (fun _ => 0) (GeneralLinearCoordinateAlgebraR6.entry K I i j)))=
        Matrix.diagonal (fun k => (LaurentPolynomial.T (w k):LaurentPolynomial K)) i j := by
  rw [cocharacterPullback,fromSpecial_entry]
  rfl

theorem toSpecial_cocharacterPullback :
    (toSpecial K I (fun _ => 0) (cocharacterPullback K I w hw)).val=
      SpecialLinearLaurentCentralizerR6.coordinates I w K hw := by
  rw [cocharacterPullback,toSpecial_fromSpecial]
  rfl

theorem cocharacterPullback_counit :
    (counitAlgHom K (LaurentPolynomial K)).comp (cocharacterPullback K I w hw)=
      counitAlgHom K (SpecialRing K I (fun _ => 0)) := by
  apply Ideal.Quotient.algHom_ext
  apply Ideal.Quotient.algHom_ext
  apply GeneralLinearDiagonalHopfR6.coordinate_algHom_ext K I (A := K)
  intro i j
  change counitAlgHom K (LaurentPolynomial K)
    (cocharacterPullback K I w hw (specialQuotient K I (fun _ => 0)
      (quotientMap K I (fun _ => 0) (GeneralLinearCoordinateAlgebraR6.entry K I i j))))=
    counitAlgHom K (SpecialRing K I (fun _ => 0))
      (specialQuotient K I (fun _ => 0) (quotientMap K I (fun _ => 0)
        (GeneralLinearCoordinateAlgebraR6.entry K I i j)))
  rw [cocharacterPullback_entry,SpecialLinearCentralizerHopfR6.counit_eq,fromSpecial_entry]
  change counitAlgHom K (LaurentPolynomial K)
    (Matrix.diagonal (fun k => (LaurentPolynomial.T (w k):LaurentPolynomial K)) i j)=
      (1:Matrix I I K) i j
  by_cases hij : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
    exact (AddMonoidAlgebra.isGroupLikeElem_single_one (R := K) (A := K) (w i)).counit_eq_one
  · simp only [Matrix.diagonal_apply_ne _ hij,map_zero,Matrix.one_apply_ne hij]

theorem cocharacterPullback_comul :
    (Algebra.TensorProduct.map (cocharacterPullback K I w hw) (cocharacterPullback K I w hw)).comp
      (comulAlgHom K (SpecialRing K I (fun _ => 0)))=
        (comulAlgHom K (LaurentPolynomial K)).comp (cocharacterPullback K I w hw) := by
  apply Ideal.Quotient.algHom_ext
  apply Ideal.Quotient.algHom_ext
  apply GeneralLinearDiagonalHopfR6.coordinate_algHom_ext K I
    (A := LaurentPolynomial K ⊗[K] LaurentPolynomial K)
  intro i j
  change (Algebra.TensorProduct.map (cocharacterPullback K I w hw) (cocharacterPullback K I w hw))
    (comulAlgHom K (SpecialRing K I (fun _ => 0))
      (specialQuotient K I (fun _ => 0) (quotientMap K I (fun _ => 0)
        (GeneralLinearCoordinateAlgebraR6.entry K I i j))))=
    comulAlgHom K (LaurentPolynomial K)
      (cocharacterPullback K I w hw (specialQuotient K I (fun _ => 0)
        (quotientMap K I (fun _ => 0) (GeneralLinearCoordinateAlgebraR6.entry K I i j))))
  rw [cocharacterPullback_entry,SpecialLinearCentralizerHopfR6.comul_entry]
  simp only [map_sum,Algebra.TensorProduct.map_tmul,cocharacterPullback_entry]
  by_cases hij : i=j
  · subst j
    simp only [Matrix.diagonal_apply,TensorProduct.ite_tmul,TensorProduct.zero_tmul,
      TensorProduct.tmul_ite,TensorProduct.tmul_zero]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    exact (AddMonoidAlgebra.isGroupLikeElem_single_one (R := K) (A := K) (w i)).comul_eq_tmul_self.symm
  · simp [Matrix.diagonal_apply,TensorProduct.ite_tmul,TensorProduct.tmul_ite,hij]

def cocharacterBialgHom : SpecialRing K I (fun _ => 0) →ₐc[K] LaurentPolynomial K :=
  .ofAlgHom (cocharacterPullback K I w hw) (cocharacterPullback_counit K I w hw)
    (cocharacterPullback_comul K I w hw)

end Feit.SpecialLinearCocharacterHopfR6
