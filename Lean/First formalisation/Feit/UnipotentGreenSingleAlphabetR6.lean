import Feit.FiniteGreenSingleAlphabetR6
import Feit.FiniteGreenMatrixValuesR3
import Feit.UnipotentPrimaryPartitionR3
import Feit.FiniteUnitaryEigenKernelProfilesR3

/-! The fixed rational Green value at an actual unipotent GL/GU matrix is
the normalized coordinate of the literal single-alphabet signed Newton
determinant. Nilpotence is mapped from the original matrix, and all other
primary labels are proved empty. No value, supplied label or Schur-involution
identity is assumed. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe v
namespace Feit.UnipotentGreenSingleAlphabetR6
open FiniteScalarFrobeniusOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open BoundedMatrixPrimaryDataR3 FinitePrimaryBasisIndicesR3
open FiniteGreenMatrixValuesR3 FiniteGreenValueCoordinatesR3
open TorusFourierSupportProjectionR6 MultialphabetSupportProjectionR6
open FiniteGreenSingleAlphabetR6 PartitionJordanStringsR3

section Coordinate
variable {O : Type*} [Fintype O] [DecidableEq O]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (d : O → ℕ) (n : ℕ) (hd : ∀ o, 0 < d o) (Q : ℚ) (hQ : Q ≠ 0)

theorem coordinate_keep (A : Finset O)
    (p : MultialphabetSymmetricCoordinatesR3.space ℚ d n n)
    (i : Index d n) (hi : supportedPattern d n A i.1) :
    (characteristicBasis h hb d n hd Q hQ).repr (keepVector ℚ d n n A p) i =
      (characteristicBasis h hb d n hd Q hQ).repr p i := by
  have he := normalized_coeff_keep ℚ d n n h hb (RingHom.id ℚ) hd Q hQ A p i
  rw [MultialphabetNormalizedBaseChangeR3.rational_normalizedBasis] at he
  change (characteristicBasis h hb d n hd Q hQ).repr (keepVector ℚ d n n A p) i =
    (if supportedPattern d n A i.1 then (characteristicBasis h hb d n hd Q hQ).repr p i else 0) at he
  simpa only [if_pos hi] using he
end Coordinate

section Linear
variable (F : Type) [Field F] [Finite F] (L : Type v) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{v,v})
  {I : Type} [Fintype I] [DecidableEq I] (hn : 1 ≤ Fintype.card I)
  (g : (Matrix I I F)ˣ) (hu : IsNilpotent (g.val - 1))

include hu

omit [IsAlgClosed L] in
theorem linearData_off (o : LinearOrbits F L (Fintype.card I))
    (ho : o ≠ fixedAlphabet (scalarFrobenius F L) (Fintype.card I) hn 1) :
    linearData F L hJordan g o = ⊥ := by
  let a : Lˣ := Quotient.out o.val
  have hq : Quotient.mk _ a = o.val := Quotient.out_eq o.val
  have ha : (a : L) ≠ 1 := by
    intro he
    apply ho
    apply Subtype.ext
    exact hq.symm.trans (congrArg (Quotient.mk _) (show a = 1 from Units.ext he))
  have hm : IsNilpotent (g.val.map (algebraMap F L) - 1) := by
    simpa only [map_sub, map_one, RingHom.mapMatrix_apply] using
      hu.map (algebraMap F L).mapMatrix
  change linearOrbitPartition F L hJordan g o.val = ⊥
  rw [← hq, linearOrbitPartition_mk]
  exact UnipotentPrimaryPartitionR3.primaryPartition_ne_one hJordan _ hm a ha

theorem linearIndex_supported :
    supportedPattern (linearDegree F L) (Fintype.card I)
      {fixedAlphabet (scalarFrobenius F L) (Fintype.card I) hn 1}
      (linearIndex F L hJordan g).1 := by
  intro o ho
  change (linearData F L hJordan g o).card = 0
  rw [linearData_off F L hJordan hn g hu o (by simpa only [Finset.mem_singleton] using ho)]
  rfl

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

theorem linearValue_singleAlphabet (lam : PartitionOf (Fintype.card I)) :
    FiniteGreenMatrixValuesR3.linearValue h hb F L hJordan lam g =
      (characteristicBasis h hb (linearDegree F L) (Fintype.card I)
        (fun o => (linearDegree_bounds F L o).1) (Nat.card F) (fieldCard_ne_zero F)).repr
      (linearOneVector (linearDegree F L) (Fintype.card I)
        (fun o => (linearDegree_bounds F L o).1)
        (fixedAlphabet (scalarFrobenius F L) (Fintype.card I) hn 1)
        (degree_fixedAlphabet (scalarFrobenius F L) (Fintype.card I) hn 1) lam)
      (linearIndex F L hJordan g) := by
  rw [linearOneVector_eq_keep]
  exact (coordinate_keep h hb (linearDegree F L) (Fintype.card I)
    (fun o => (linearDegree_bounds F L o).1) (Nat.card F) (fieldCard_ne_zero F)
    _ _ _ (linearIndex_supported F L hJordan hn g hu)).symm
end Linear

section Unitary
open CenteredStandardUnitaryGroupR3 StandardUnitaryPrimaryDataNR3
open FiniteUnitaryEigenKernelProfilesR3
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (L : Type v) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{v,v})
  (n : ℕ) (hn : 1 ≤ n) (g : standardGU F K hquad n)
  (hu : IsNilpotent (g.val.val - 1))

include hu

omit [IsAlgClosed L] in
theorem standardData_off (o : UnitaryOrbits F L n)
    (ho : o ≠ fixedAlphabet (inverseFrobenius F L) n hn 1) :
    standardDataN F K L hquad e hJordan n g o = ⊥ := by
  let a : Lˣ := Quotient.out o.val
  have hq : Quotient.mk _ a = o.val := Quotient.out_eq o.val
  have ha : (a : L) ≠ 1 := by
    intro he
    apply ho
    apply Subtype.ext
    exact hq.symm.trans (congrArg (Quotient.mk _) (show a = 1 from Units.ext he))
  have hm : IsNilpotent (g.val.val.map e - 1) := by
    have hm' := hu.map e.toRingHom.mapMatrix
    have he : e.toRingHom.mapMatrix (g.val.val - 1) = g.val.val.map e - 1 := by
      ext i j
      simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply]
    rw [he] at hm'
    exact hm'
  rw [standardDataN_value F K L hquad e hJordan n g o a hq]
  exact UnipotentPrimaryPartitionR3.primaryPartition_ne_one hJordan _ hm a ha

theorem standardIndex_supported :
    supportedPattern (unitaryDegree F L) n {fixedAlphabet (inverseFrobenius F L) n hn 1}
      (standardIndex F K L hquad e hJordan n g).1 := by
  intro o ho
  change (standardDataN F K L hquad e hJordan n g o).card = 0
  rw [standardData_off F K hquad L e hJordan n hn g hu o
    (by simpa only [Finset.mem_singleton] using ho)]
  rfl

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

theorem unitaryValue_singleAlphabet (lam : PartitionOf n) :
    FiniteGreenMatrixValuesR3.unitaryValue h hb F K L hquad e hJordan n lam g =
      (characteristicBasis h hb (unitaryDegree F L) n
        (fun o => (unitaryDegree_bounds F L o).1) (-(Nat.card F : ℚ))
        (neg_ne_zero.mpr (fieldCard_ne_zero F))).repr
      (unitaryOneVector (unitaryDegree F L) n (fun o => (unitaryDegree_bounds F L o).1)
        (fixedAlphabet (inverseFrobenius F L) n hn 1)
        (degree_fixedAlphabet (inverseFrobenius F L) n hn 1) lam)
      (standardIndex F K L hquad e hJordan n g) := by
  rw [unitaryOneVector_eq_keep]
  exact (coordinate_keep h hb (unitaryDegree F L) n
    (fun o => (unitaryDegree_bounds F L o).1) (-(Nat.card F : ℚ))
    (neg_ne_zero.mpr (fieldCard_ne_zero F)) _ _ _
    (standardIndex_supported F K hquad L e hJordan n hn g hu)).symm
end Unitary

end Feit.UnipotentGreenSingleAlphabetR6
