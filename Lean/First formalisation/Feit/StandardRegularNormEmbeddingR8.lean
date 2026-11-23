import Feit.RegularWordOrderedNormR8
import Feit.StandardLinearRegularMatrixR8
import Feit.StandardUnitaryRegularMatrixR8
import Feit.SourceOptionalWordMatrixR8

/-! The literal semidirect left power of each original GL/GU preferred
word maps to the SAME ordered norm in the algebraic coefficient field.
This retains the actual left matrix and does not quotient by scalars. -/
noncomputable section
open Matrix
namespace Feit.StandardRegularNormEmbeddingR8
open CorrectedAutomorphismNormR6 FiniteFieldFixedMatricesR3
namespace Linear
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] (n p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]

theorem left_power (Y : GeneralLinearGroup (Fin n) F) (b : Bool) (k r : ℕ) :
    unitEmbedding (algebraMap F L)
      ((StandardLinearRegularWordR8.word F n p Y (if b then 1 else 0) k)^r).left=
    orderedNorm (StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b)
      (unitEmbedding (algebraMap F L) Y) r := by
  apply RegularWordOrderedNormR8.embedded_left_power
    (StandardLinearRegularActionR8.productAction F (Fin n) p)
    (StandardLinearRegularWordR8.word F n p Y (if b then 1 else 0) k)
  intro x
  change unitEmbedding (algebraMap F L)
    (StandardLinearRegularActionR8.productAction F (Fin n) p
      (StandardLinearRegularWordR8.preferred F p (if b then 1 else 0) k) x)=_
  rw [StandardLinearRegularMatrixR8.preferred_action]
  exact MatrixGraphFieldWordR7.word_embedding (Fin n) L F (algebraMap F L) b
    (SourceOptionalWordActionR8.linearPrimeRing F p k) (iterateFrobeniusEquiv L p k)
    (SourceOptionalWordActionR8.linearPrimeRing_extension F L p k) x
end Linear
namespace Unitary
open CenteredStandardUnitaryGroupR3
variable (F K L : Type) [Field F] [Finite F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (n p : ℕ) [Fact p.Prime] [CharP L p]
  [Algebra (ZMod p) K] (e : K→ₐ[F]L)

theorem left_power (f : ℕ) (hq : Nat.card F=p^f)
    (Y : standardGU F K hquad n) (b : Bool) (k r : ℕ) :
    unitEmbedding e.toRingHom
      (((StandardUnitaryRegularWordR8.word F K hquad n p Y f (if b then 1 else 0) k)^r).left).val=
    orderedNorm (StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b)
      (unitEmbedding e.toRingHom Y.val) r := by
  let j : standardGU F K hquad n→*GeneralLinearGroup (Fin n) L :=
    (unitEmbedding e.toRingHom).comp (standardGU F K hquad n).subtype
  exact RegularWordOrderedNormR8.embedded_left_power
    (StandardUnitaryRegularActionR8.regularAction F K hquad n p)
    (StandardUnitaryRegularWordR8.word F K hquad n p Y f (if b then 1 else 0) k) j
    (StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b)
    (fun x=>by
      change unitEmbedding e.toRingHom
        (StandardUnitaryRegularActionR8.regularAction F K hquad n p
          (StandardUnitaryRegularWordR8.preferred F K hquad p f (if b then 1 else 0) k) x).val=_
      rw [StandardUnitaryRegularMatrixR8.preferred_action F K hquad n p f hq]
      exact UnitaryPrimeWordEmbeddingR7.word_embedding F K hquad p L e n k b x) r
end Unitary
end Feit.StandardRegularNormEmbeddingR8
