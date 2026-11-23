import Feit.GreenCoordinateFieldR4
import Feit.DualSchurCoefficientFieldR4
import Feit.FiniteDualGreenMatrixValuesR4

/-! Field bounds for the actual full-dual GL/GU matrix-value functions.
The supported genuine torus characters control the constructed Fourier--Schur
polynomial, the rational normalized basis preserves its coefficient field,
and canonical matrix primary indices give actual values in that field.
Only the inherited Hall--Littlewood/Jordan inputs remain explicit. No
irreducible-character or individual-constituent comparison is assumed. -/

noncomputable section
universe u v w t
namespace Feit.DualGreenValueFieldR4
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteTorusMinimalCharacterR3 FiniteScalarFrobeniusOrbitsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteDualSchurPolynomialsR3 FiniteDualGreenCoordinatesR3
open FiniteDualGreenMatrixValuesR4 FinitePrimaryBasisIndicesR3
open FiniteGreenMatrixValuesR3 GreenCoordinateFieldR4 DualSchurCoefficientFieldR4
open NilpotentJordanBasisInputR3 CenteredStandardUnitaryGroupR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

section Coordinates
variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n : ℕ)

theorem linearCoordinate_field_eq (lam : LinearLabels F L n) :
    characterField (linearCoordinate h hb F L n lam) =
      characterField (fun a => (linearExpression F L n lam).coeff a) := by
  classical
  exact coordinateField_eq h hb _ n (fun o => (linearDegree_bounds F L o).1)
    (Nat.card F) (fieldCard_ne_zero F) (linearVector F L n lam)

theorem unitaryCoordinate_field_eq (lam : UnitaryLabels F L n) :
    characterField (unitaryCoordinate h hb F L n lam) =
      characterField (fun a => (unitaryExpression F L n lam).coeff a) := by
  classical
  exact coordinateField_eq h hb _ n (fun o => (unitaryDegree_bounds F L o).1)
    (-(Nat.card F : ℚ)) (neg_ne_zero.mpr (fieldCard_ne_zero F)) (unitaryVector F L n lam)

theorem linearCoordinate_field_le (lam : LinearLabels F L n) :
    characterField (linearCoordinate h hb F L n lam) ≤
      supportField (scalarFrobenius F L) (commonLevel n) n lam.val := by
  rw [linearCoordinate_field_eq]
  exact linearExpression_field_le F L n lam

theorem unitaryCoordinate_field_le (lam : UnitaryLabels F L n) :
    characterField (unitaryCoordinate h hb F L n lam) ≤
      supportField (inverseFrobenius F L) (commonLevel n) n lam.val := by
  rw [unitaryCoordinate_field_eq]
  exact unitaryExpression_field_le F L n lam

theorem linearCoordinate_mem (K : IntermediateField ℚ ℂ) (lam : LinearLabels F L n)
    (hK : ∀ o, 0 < (lam.val o).card → ∀ x,
      (representative (scalarFrobenius F L) (commonLevel n) n o x : ℂ) ∈ K)
    (i : Index (linearDegree F L (n := n)) n) :
    linearCoordinate h hb F L n lam i ∈ K :=
  ((linearCoordinate_field_le h hb F L n lam).trans
    ((supportField_le_iff _ _ _ _ K).mpr hK)) (mem_characterField _ i)

theorem unitaryCoordinate_mem (K : IntermediateField ℚ ℂ) (lam : UnitaryLabels F L n)
    (hK : ∀ o, 0 < (lam.val o).card → ∀ x,
      (representative (inverseFrobenius F L) (commonLevel n) n o x : ℂ) ∈ K)
    (i : Index (unitaryDegree F L (n := n)) n) :
    unitaryCoordinate h hb F L n lam i ∈ K :=
  ((unitaryCoordinate_field_le h hb F L n lam).trans
    ((supportField_le_iff _ _ _ _ K).mpr hK)) (mem_characterField _ i)
end Coordinates

section Linear
variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {I : Type v} [Fintype I] [DecidableEq I]

theorem linearValue_field_le (lam : LinearLabels F L (Fintype.card I)) :
    characterField (linearValue h hb F L hJordan lam) ≤
      supportField (scalarFrobenius F L) (commonLevel (Fintype.card I))
        (Fintype.card I) lam.val :=
  (characterField_comp_le (linearCoordinate h hb F L (Fintype.card I) lam)
    (linearIndex F L hJordan)).trans (linearCoordinate_field_le h hb F L _ lam)

theorem linearValue_field_le_cyclotomic (lam : LinearLabels F L (Fintype.card I)) :
    characterField (linearValue h hb F L hJordan lam) ≤
      cyclotomicField (Nat.card (fixedTorus (scalarFrobenius F L)
        (commonLevel (Fintype.card I)))) :=
  (linearValue_field_le h hb F L hJordan lam).trans
    (supportField_le_cyclotomic _ _ _ _)
end Linear

section LinearN
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

omit [IsAlgClosed L] in
private theorem linearSupportField_cast {n m : ℕ} (he : n = m)
    (lam : LinearLabels F L n) :
    supportField (scalarFrobenius F L) (commonLevel m) m
      (cast (congrArg (LinearLabels F L) he) lam).val =
      supportField (scalarFrobenius F L) (commonLevel n) n lam.val := by
  cases he
  rfl

theorem linearValueN_field_le (hJordan : NilpotentJordanBasisInput.{0,0})
    (n : ℕ) (lam : LinearLabels F L n) :
    characterField (linearValueN h hb F L hJordan n lam) ≤
      supportField (scalarFrobenius F L) (commonLevel n) n lam.val := by
  have hh := linearValue_field_le h hb F L hJordan
    (cast (congrArg (LinearLabels F L) (Fintype.card_fin n).symm) lam)
  rw [linearSupportField_cast F L (Fintype.card_fin n).symm lam] at hh
  exact hh
end LinearN

section Unitary
variable (F : Type w) [Field F] [Finite F] (K : Type t) [Field K] [Algebra F K]
  (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInput.{u,u}) (n : ℕ)

theorem unitaryValue_field_le (lam : UnitaryLabels F L n) :
    characterField (unitaryValue h hb F K L hquad e hJordan n lam) ≤
      supportField (inverseFrobenius F L) (commonLevel n) n lam.val :=
  (characterField_comp_le (unitaryCoordinate h hb F L n lam)
    (standardIndex F K L hquad e hJordan n)).trans
      (unitaryCoordinate_field_le h hb F L n lam)

theorem unitaryValue_field_le_cyclotomic (lam : UnitaryLabels F L n) :
    characterField (unitaryValue h hb F K L hquad e hJordan n lam) ≤
      cyclotomicField (Nat.card (fixedTorus (inverseFrobenius F L) (commonLevel n))) :=
  (unitaryValue_field_le h hb F K L hquad e hJordan n lam).trans
    (supportField_le_cyclotomic _ _ _ _)
end Unitary

end Feit.DualGreenValueFieldR4
