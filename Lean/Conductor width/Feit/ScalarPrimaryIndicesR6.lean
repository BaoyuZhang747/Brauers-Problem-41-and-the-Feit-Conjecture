import Feit.MatrixEigenKernelScalarR6
import Feit.ScalarOrbitTranslationR6
import Feit.MultialphabetPermutationR6
import Feit.DeterminantScalarTorusR5
import Feit.FiniteGreenMatrixValuesR3

/-! Actual primary labels and normalized basis indices under scalar matrix
multiplication. The scalar is embedded by the same coefficient map as the
matrix; no primary-label or conjugacy-class identification is supplied. -/

noncomputable section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
universe u v w t
namespace Feit.ScalarPrimaryIndicesR6
open MatrixEigenKernelScalarR6 ScalarOrbitTranslationR6
open FinitePrimaryBasisIndicesR3 FiniteScalarFrobeniusOrbitsR3
open FiniteMatrixPrimaryOrbitsR3 BoundedMatrixPrimaryDataR3
open NilpotentJordanBasisInputR3 DeterminantScalarTorusR5

section Index
variable {O : Type*} [Fintype O] [DecidableEq O] (d : O → ℕ) (n : ℕ)
  (hd : ∀ o, 0 < d o) (e : Equiv.Perm O) (he : ∀ o, d (e o) = d o)
  (μ : O → YoungDiagram) (hμ : ∑ o, d o * (μ o).card = n)

omit [DecidableEq O] in
theorem index_pullback (hν : ∑ o, d o * (μ (e.symm o)).card = n) :
    MultialphabetPermutationR6.indexMap d n n e he (index d n μ hd hμ) =
      index d n (fun o => μ (e.symm o)) hd hν := rfl

end Index

section Linear
variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {I : Type v} [Fintype I] [DecidableEq I]

omit [IsAlgClosed L] in
theorem linearData_value (g : (Matrix I I F)ˣ)
    (o : LinearOrbits F L (Fintype.card I)) (a : Lˣ) (ha : Quotient.mk _ a = o.val) :
    linearData F L hJordan g o =
      MatrixPrimaryPartitionR3.primaryPartition hJordan (g.val.map (algebraMap F L)) (a : L) := by
  change linearOrbitPartition F L hJordan g o.val = _
  rw [← ha]
  rfl

omit [Finite F] [Algebra.IsAlgebraic F L] [IsAlgClosed L] in
theorem map_scalar_mul (x : Fˣ) (g : (Matrix I I F)ˣ) :
    ((Matrix.GeneralLinearGroup.scalar I x * g).val.map (algebraMap F L)) =
      algebraMap F L (x : F) • g.val.map (algebraMap F L) := by
  rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    ← Matrix.smul_eq_diagonal_mul]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

theorem linearData_scalar (x : Fˣ) (g : (Matrix I I F)ˣ)
    (o : LinearOrbits F L (Fintype.card I)) :
    linearData F L hJordan (Matrix.GeneralLinearGroup.scalar I x * g)
      (boundedEquiv (scalarFrobenius F L) (Fintype.card I) (linearUnitsEquiv F L x) o) =
      linearData F L hJordan g o := by
  obtain ⟨a,ha⟩ := Quotient.exists_rep o.val
  rw [linearData_value F L hJordan g o a ha]
  rw [linearData_value F L hJordan _ _ ((linearUnitsEquiv F L x).val*a) (by
    change Quotient.mk _ _ = orbitMap _ _ o.val
    rw [← ha]; rfl)]
  rw [map_scalar_mul]
  exact primaryPartition_smul hJordan _ (algebraMap F L (x : F))
    ((map_ne_zero (algebraMap F L)).mpr (Units.ne_zero x)) (a : L)

theorem linearIndex_scalar_pullback (x : Fˣ) (g : (Matrix I I F)ˣ) :
    MultialphabetPermutationR6.indexMap (linearDegree F L) (Fintype.card I) (Fintype.card I)
      (boundedEquiv (scalarFrobenius F L) (Fintype.card I) (linearUnitsEquiv F L x)⁻¹)
      (boundedEquiv_degree _ _ _)
      (linearIndex F L hJordan (Matrix.GeneralLinearGroup.scalar I x * g)) =
      linearIndex F L hJordan g := by
  classical
  let e := boundedEquiv (scalarFrobenius F L) (Fintype.card I) (linearUnitsEquiv F L x)⁻¹
  have hh : (fun o => linearData F L hJordan (Matrix.GeneralLinearGroup.scalar I x*g)
      (e.symm o)) = linearData F L hJordan g := by
    funext o
    exact linearData_scalar F L hJordan x g o
  have hs : ∑ o, linearDegree F L o *
      (linearData F L hJordan (Matrix.GeneralLinearGroup.scalar I x*g) (e.symm o)).card =
      Fintype.card I := by
    simp_rw [congrFun hh]
    exact linearData_total_degree F L hJordan g
  change MultialphabetPermutationR6.indexMap _ _ _ e _
    (index _ _ _ _ _) = _
  rw [index_pullback _ _ _ e _ _ _ hs]
  exact index_eq_of_data_eq _ _ _ _ _ _ _ hh

end Linear

section Unitary
open CenteredStandardUnitaryGroupR3 CenteredUnitaryScalarCentralizerR3
open QuadraticFiniteFieldTraceOneR2 FiniteUnitaryEigenKernelProfilesR3
open StandardUnitaryPrimaryDataNR3 FiniteGreenMatrixValuesR3
variable (F : Type w) [Field F] [Finite F] (K : Type t) [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (n : ℕ)

def standardScalar (x : normOneUnits F K hquad) : standardGU F K hquad n :=
  ⟨Matrix.GeneralLinearGroup.scalar (Fin n) x.val, by
    rw [mem_standardGU]
    change ((Matrix.diagonal (fun _ : Fin n => (x.val : K))).map (sigma F K hquad)).transpose *
      Matrix.diagonal (fun _ : Fin n => (x.val : K)) = 1
    rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal]
    have hx := (mem_normOneUnits F K hquad x.val).mp x.property
    simpa only [hx] using (Matrix.diagonal_one : Matrix.diagonal (fun _ : Fin n => (1 : K)) = 1)⟩

variable (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (eK : K →ₐ[F] L) (hJordan : NilpotentJordanBasisInput.{u,u})

theorem standardData_scalar (x : normOneUnits F K hquad) (g : standardGU F K hquad n)
    (o : UnitaryOrbits F L n) :
    standardDataN F K L hquad eK hJordan n (standardScalar F K hquad n x * g)
      (boundedEquiv (inverseFrobenius F L) n (unitaryUnitsEquiv F L K hquad eK x) o) =
      standardDataN F K L hquad eK hJordan n g o := by
  obtain ⟨a,ha⟩ := Quotient.exists_rep o.val
  rw [standardDataN_value F K L hquad eK hJordan n g o a ha]
  rw [standardDataN_value F K L hquad eK hJordan n _ _
    ((unitaryUnitsEquiv F L K hquad eK x).val*a) (by
      change Quotient.mk _ _ = orbitMap _ _ o.val
      rw [← ha]; rfl)]
  have hm : ((standardScalar F K hquad n x*g).val.val.map eK) =
      eK (x.val : K) • g.val.val.map eK := by
    change ((Matrix.GeneralLinearGroup.scalar (Fin n) x.val*g.val).val.map eK) = _
    rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      ← Matrix.smul_eq_diagonal_mul]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [hm]
  exact primaryPartition_smul hJordan _ (eK (x.val : K))
    ((map_ne_zero eK).mpr (Units.ne_zero x.val)) (a : L)

theorem standardIndex_scalar_pullback (x : normOneUnits F K hquad)
    (g : standardGU F K hquad n) :
    MultialphabetPermutationR6.indexMap (unitaryDegree F L) n n
      (boundedEquiv (inverseFrobenius F L) n (unitaryUnitsEquiv F L K hquad eK x)⁻¹)
      (boundedEquiv_degree _ _ _)
      (standardIndex F K L hquad eK hJordan n (standardScalar F K hquad n x*g)) =
      standardIndex F K L hquad eK hJordan n g := by
  classical
  let e := boundedEquiv (inverseFrobenius F L) n (unitaryUnitsEquiv F L K hquad eK x)⁻¹
  have hh : (fun o => standardDataN F K L hquad eK hJordan n
      (standardScalar F K hquad n x*g) (e.symm o)) =
      standardDataN F K L hquad eK hJordan n g := by
    funext o
    exact standardData_scalar F K hquad n L eK hJordan x g o
  have hs : ∑ o, unitaryDegree F L o *
      (standardDataN F K L hquad eK hJordan n (standardScalar F K hquad n x*g)
        (e.symm o)).card = n := by
    simp_rw [congrFun hh]
    exact standardDataN_total_degree F K L hquad eK hJordan n g
  change MultialphabetPermutationR6.indexMap _ _ _ e _ (index _ _ _ _ _) = _
  rw [index_pullback _ _ _ e _ _ _ hs]
  exact index_eq_of_data_eq _ _ _ _ _ _ _ hh

end Unitary
end Feit.ScalarPrimaryIndicesR6
