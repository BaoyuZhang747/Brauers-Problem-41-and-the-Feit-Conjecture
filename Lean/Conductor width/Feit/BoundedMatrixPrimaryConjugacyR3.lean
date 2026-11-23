import Feit.BoundedMatrixPrimaryDataR3

/-! The constructed primary labels are actual class data: conjugation in
finite GL or the literal signed GU group preserves every orbit partition,
and hence the data on the full bounded alphabet. This uses actual kernel
similarity, not a supplied conjugacy parametrization. -/

noncomputable section
universe u v w t
namespace Feit.BoundedMatrixPrimaryConjugacyR3
open MatrixPrimaryPartitionR3 FiniteMatrixPrimaryOrbitsR3 BoundedMatrixPrimaryDataR3
open NilpotentJordanBasisInputR3 FiniteFieldFixedMatricesR3

section MappedMatrix
variable (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {L : Type u} [Field L] {I : Type v} [Fintype I] [DecidableEq I]
  {E : Type*} [Field E]

theorem mapped_primary_conjugate (e : E →+* L) (c g : (Matrix I I E)ˣ) (a : L) :
    primaryPartition hJordan ((c * g * c⁻¹).val.map e) a =
      primaryPartition hJordan (g.val.map e) a := by
  change primaryPartition hJordan (unitEmbedding e (c * g * c⁻¹)).val a =
    primaryPartition hJordan (unitEmbedding e g).val a
  rw [map_mul, map_mul, map_inv]
  exact primaryPartition_conjugate hJordan (unitEmbedding e c) (unitEmbedding e g).val a

end MappedMatrix

section Linear
variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {I : Type v} [Fintype I] [DecidableEq I]

theorem linearOrbitPartition_conjugate (c g : (Matrix I I F)ˣ) :
    linearOrbitPartition F L hJordan (c * g * c⁻¹) = linearOrbitPartition F L hJordan g := by
  funext q
  refine Quotient.inductionOn q ?_
  intro a
  exact mapped_primary_conjugate hJordan (algebraMap F L) c g (a : L)

theorem linearData_conjugate (c g : (Matrix I I F)ˣ) :
    linearData F L hJordan (c * g * c⁻¹) = linearData F L hJordan g := by
  funext q
  exact congrFun (linearOrbitPartition_conjugate F L hJordan c g) q.val

end Linear

section Unitary
variable (F : Type w) [Field F] [Finite F] (K : Type t) [Field K] [Algebra F K]
  (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {S : Type v} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

theorem unitaryOrbitPartition_conjugate
    (c g : CenteredUnitaryFiltrationR2.unitarySubgroup F K hquad lengths) :
    unitaryOrbitPartition F K L hquad e hJordan lengths (c * g * c⁻¹) =
      unitaryOrbitPartition F K L hquad e hJordan lengths g := by
  funext q
  refine Quotient.inductionOn q ?_
  intro a
  exact mapped_primary_conjugate hJordan e.toRingHom c.val g.val (a : L)

theorem unitaryData_conjugate
    (c g : CenteredUnitaryFiltrationR2.unitarySubgroup F K hquad lengths) :
    unitaryData F K L hquad e hJordan lengths (c * g * c⁻¹) =
      unitaryData F K L hquad e hJordan lengths g := by
  funext q
  exact congrFun (unitaryOrbitPartition_conjugate F K L hquad e hJordan lengths c g) q.val

end Unitary
end Feit.BoundedMatrixPrimaryConjugacyR3
