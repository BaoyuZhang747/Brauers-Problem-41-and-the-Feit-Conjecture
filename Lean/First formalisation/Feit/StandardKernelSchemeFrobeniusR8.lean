import Feit.SpecialLinearInnerGraphFrobeniusR8
import Feit.StandardKernelSchemeActionR8
import Feit.StandardLinearFixedPointsR6
import Feit.StandardUnitaryFixedPointsR6

/-! The actual finite regular field kernels commute, as scheme maps,
with the original GL or GU Frobenius word. Fixedness of the full left
matrix follows from its original finite group coordinates. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardKernelSchemeFrobeniusR8
open SpecialLinearInnerGraphFrobeniusR8 FiniteFieldFixedMatricesR3
open StandardUnitaryMatrixActionsR7 MatrixGraphFrobeniusR3

namespace Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (f : ℕ) (hq : Nat.card F=p^f)

include hq in
theorem commutes_F (x : StandardLinearKernelAlgebraicActionR8.kernel F n p) :
    (StandardKernelSchemeActionR8.Linear.action F L n p x).hom ≫
      SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1=
    SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1 ≫
      (StandardKernelSchemeActionR8.Linear.action F L n p x).hom := by
  have hC : matrixAction L (qFrobeniusEquiv F L) false
      (unitEmbedding (algebraMap F L) x.val.left)=
        unitEmbedding (algebraMap F L) x.val.left :=
    (StandardLinearFixedPointsR6.equiv F L n x.val.left).property
  exact action_commutes_word F L (Fin n) p f hq false _ hC x.val.right.1
end Linear

namespace Unitary
open CenteredStandardUnitaryGroupR3
variable (F K L : Type) [Field F] [Finite F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (n p : ℕ)
  [Fact p.Prime] [CharP L p] [Algebra (ZMod p) K]
  (f : ℕ) (hq : Nat.card F=p^f) (e : K→ₐ[F]L)

theorem commutes_F (x : StandardUnitaryKernelAlgebraicActionR8.kernel F K hquad n p f) :
    (StandardKernelSchemeActionR8.Unitary.action F K L hquad n p f hq e.toRingHom x).hom ≫
      SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1=
    SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1 ≫
      (StandardKernelSchemeActionR8.Unitary.action F K L hquad n p f hq e.toRingHom x).hom := by
  have hh : StandardUnitaryFixedPointsR6.standardF F L n
      (unitEmbedding e.toRingHom x.val.left.val)=unitEmbedding e.toRingHom x.val.left.val :=
    (StandardUnitaryFixedPointsR6.equiv F L n K hquad e x.val.left).property
  rw [StandardUnitaryFixedPointsR6.standardF_apply] at hh
  have hC : matrixAction L (qFrobeniusEquiv F L) true
      (unitEmbedding e.toRingHom x.val.left.val)=
        unitEmbedding e.toRingHom x.val.left.val := hh
  exact action_commutes_word F L (Fin n) p f hq true _ hC
    (StandardKernelSchemeActionR8.Unitary.sign F K hquad n p f hq x)
end Unitary
end Feit.StandardKernelSchemeFrobeniusR8
