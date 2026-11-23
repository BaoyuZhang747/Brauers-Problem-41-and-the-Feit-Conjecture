import Feit.StandardLinearFixedActionsR6
import Feit.StandardUnitaryMatrixActionsR7
import Feit.MatrixPrimeFrobeniusR6

/-! Actual prime-power field words commute with the ORIGINAL coefficient
embedding. The finite characteristic is derived from the same injective
embedding into L; no arbitrary field-action comparison is assumed. -/
noncomputable section
namespace Feit.FinitePrimeWordEmbeddingR7
open Matrix MatrixGraphFrobeniusR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

def finiteChar : CharP F p where
  cast_eq_zero_iff n := by
    rw [←(algebraMap F L).injective.eq_iff,map_natCast,map_zero]
    exact CharP.cast_eq_zero_iff L p n

def primeField (k : ℕ) : F≃+*F := by
  letI : CharP F p := finiteChar F L p
  exact iterateFrobeniusEquiv F p k

theorem primeField_apply (k : ℕ) (x : F) : primeField F L p k x=x^(p^k) := rfl

theorem primeField_extension (k : ℕ) (x : F) :
    iterateFrobeniusEquiv L p k (algebraMap F L x)=algebraMap F L (primeField F L p k x) := by
  simp only [primeField,iterateFrobeniusEquiv_def,map_pow]

theorem word_embedding (n k : ℕ) (b : Bool) (g : GeneralLinearGroup (Fin n) F) :
    unitEmbedding (algebraMap F L) (matrixAction F (primeField F L p k) b g)=
      matrixAction L (iterateFrobeniusEquiv L p k) b (unitEmbedding (algebraMap F L) g) := by
  cases b
  · exact StandardLinearFixedActionsR6.equiv_coefficients F L n
      (primeField F L p k) (iterateFrobeniusEquiv L p k) (primeField_extension F L p k) g
  · exact StandardLinearFixedActionsR6.equiv_graph_coefficients F L n
      (primeField F L p k) (iterateFrobeniusEquiv L p k) (primeField_extension F L p k) g

theorem scalar_stabilization (n k : ℕ) (b : Bool)
    (s t c : GeneralLinearGroup (Fin n) F) (z : Lˣ)
    (hc : unitEmbedding (algebraMap F L) c=GeneralLinearGroup.scalar _ z)
    (hs : (MulAut.conj t*matrixAction F (I:=Fin n) (primeField F L p k) b) s=c*s) :
    (MulAut.conj (unitEmbedding (algebraMap F L) t)*
      matrixAction L (I:=Fin n) (iterateFrobeniusEquiv L p k) b)
        (unitEmbedding (algebraMap F L) s)=
      GeneralLinearGroup.scalar _ z*unitEmbedding (algebraMap F L) s := by
  have he := congrArg (unitEmbedding (algebraMap F L)) hs
  change unitEmbedding (algebraMap F L) (t*matrixAction F (primeField F L p k) b s*t⁻¹)=_ at he
  rw [map_mul,map_mul,map_inv,word_embedding,map_mul,hc] at he
  exact he
end Feit.FinitePrimeWordEmbeddingR7
