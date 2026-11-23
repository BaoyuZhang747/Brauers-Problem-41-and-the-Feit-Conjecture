import Feit.TwoAlphabetTensorVectorsR6
import Feit.ChosenNewtonMonomialR6
import Feit.SourceUniformChosenCoordinatesR6

/-! The actual chosen tensor factor, including its literal degree cast, has
one-row transpose coefficient one. The source specialization derives the
row covector from the original shortest scalar fiber. No tensor functional
or character value is a premise. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.TwoAlphabetChosenCoordinateR6
open MvPolynomial TwoAlphabetNewtonTensorR6 TwoAlphabetTensorVectorsR6
open FiniteHomogeneousSymmetricR3 FiniteSchurTransposeR6 SupportedSingleAlphabetR6
open CenteredThetaFunctionalComparisonR6 PartitionShapeEquivalenceR3 PartitionJordanStringsR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (n D : ℕ) (m : (Bool × Fin D) →₀ ℕ) (b : Bool) (d : ℕ)
  (hd : localDegree D m b = d) (hdn : d≤n)

include homega in
theorem omega_castLocalVector :
    (schurTranspose h hb ht ℂ n d hdn (castSpace n hd
      (localVector ℂ n D (fun _ i => (-1 : ℂ)^i.val) m b))).val =
      ∏ i : Fin D, (psum (Fin n) ℂ (i.val+1))^(m (b,i)) := by
  have hr : localDegree D m b ≤ n := hd.trans_le hdn
  rw [FiniteSchurTransposeDegreeCastR6.schurTranspose_cast h hb ht n hd hr hdn,
    castSpace_val]
  exact ChosenNewtonMonomialR6.omega_of_signed_monomial ℂ n D (fun i => m (b,i))
    h hb ht homega hr _ rfl

include homega in
theorem oneLetter_omega_castLocalVector (v : Fin n) :
    FiniteOneLetterExtractionR6.oneLetter ℂ v
      (schurTranspose h hb ht ℂ n d hdn (castSpace n hd
        (localVector ℂ n D (fun _ i => (-1 : ℂ)^i.val) m b))).val =
      Polynomial.X^d := by
  rw [omega_castLocalVector h hb ht homega n D m b d hd hdn, map_prod]
  simp only [map_pow, FiniteOneLetterExtractionR6.oneLetter_psum ℂ v _ (Nat.succ_pos _),
    ← pow_mul, Finset.prod_pow_eq_pow_sum]
  apply congrArg (fun z => (Polynomial.X : Polynomial ℂ)^z)
  simpa only [localDegree, Nat.mul_comm] using hd

variable (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)

include homega hmon in
theorem castLocalVector_coordinate (q : ℤ) (hn : 0<n) (mu : PartitionOf d)
    (hmu : SchurMonomialTriangularityInputR6.rowExponent ((allEquiv n d hdn).symm mu) =
      Finsupp.single (⟨0,hn⟩ : Fin n) d) :
    transposeCoefficient h hb ht q n d hdn mu (castSpace n hd
      (localVector ℂ n D (fun _ i => (-1 : ℂ)^i.val) m b)) = 1 := by
  rw [ChosenOneRowFunctionalR6.transposeCoefficient_eq_oneLetter h hb ht hmon
    q hn hdn _ mu hmu, oneLetter_omega_castLocalVector h hb ht homega n D m b d hd hdn]
  simp

open SourceUniformAllocationShapesR6 CenteredUnipotentCharacterValuesR2
open CenteredScalarFiberCoordinatesR5 CenteredLinearScalarCentralizerR5 WeightedZeroGradeBlocksR3

omit b d hd hdn in
include homega hmon in
theorem uniform_chosen_coordinate (k a : ℕ) (hk : 0<k) (ha : 0<a)
    (c : Weight (color (uniformLengths k a) (shortest a ha))) (hc : c.val=1)
    (q : ℤ) (hn : 0<n)
    (hkn : (∑ s, fiberLengths (uniformLengths k a) (shortest a ha) c s)≤n)
    (hdegree : localDegree D m true=k) :
    transposeCoefficient h hb ht q n _ hkn
      (CenteredFactorPartitionR6.fiberPartition (uniformLengths k a)
        (fun s => Nat.mul_pos hk (Nat.sub_pos_of_lt s.isLt)) (shortest a ha) c)
      (castSpace n (hdegree.trans (SourceUniformChosenCoordinatesR6.actual_degree k a hk ha c hc).symm)
        (localVector ℂ n D (fun _ i => (-1 : ℂ)^i.val) m true)) = 1 := by
  exact castLocalVector_coordinate h hb ht homega n D m true _ _ hkn hmon q hn _
    (SourceUniformChosenCoordinatesR6.actual_rowExponent k a hk ha c hc n hn hkn)

end Feit.TwoAlphabetChosenCoordinateR6
