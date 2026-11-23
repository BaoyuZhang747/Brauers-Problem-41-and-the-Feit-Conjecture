import Feit.StandardLinearKernelAlgebraicActionR8
import Feit.StandardUnitaryKernelAlgebraicActionR8
import Feit.StandardLinearFixedPointsR6
import Feit.StandardUnitaryFixedPointsR6
import Feit.ClassicalBlockInnerGeometryR7

/-! The literal algebraic actions of the actual field kernels commute
with the original Frobenius and kill the entire regular scalar subgroup.
Their regular elements act by the SAME embedded inner conjugation. -/
noncomputable section
open scoped Classical
namespace Feit.StandardKernelAlgebraicPropertiesR8
open Matrix FiniteFieldFixedMatricesR3 MatrixGraphFrobeniusR3

namespace Linear
open StandardLinearKernelAlgebraicActionR8
variable (F L : Type) [Field F] [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

theorem commutes_F (x : kernel F n p) :
    Commute (action F L n p x) (FiniteClassicalLangStatementR6.linearFrobenius F L n) := by
  have hl : FiniteClassicalLangStatementR6.linearFrobenius F L n
      (unitEmbedding (algebraMap F L) x.val.left)=unitEmbedding (algebraMap F L) x.val.left :=
    (StandardLinearFixedPointsR6.equiv F L n x.val.left).property
  have hp : ∀g, StandardLinearRegularActionR8.graphHom L (Fin n) x.val.right.1
      (FiniteClassicalLangStatementR6.linearFrobenius F L n g)=
        FiniteClassicalLangStatementR6.linearFrobenius F L n
          (StandardLinearRegularActionR8.graphHom L (Fin n) x.val.right.1 g) := by
    intro g
    rcases LinearGraphFieldWordsR6.graph_coordinate_cases x.val.right.1 with hb|hb
    · rw [hb,map_one]
      rfl
    · rw [hb]
      simp only [StandardLinearRegularActionR8.graphHom,
        show Multiplicative.ofAdd (1:ZMod 2)≠1 by decide,ite_false]
      apply Units.ext
      rfl
  apply MulEquiv.ext
  intro g
  change action F L n p x (FiniteClassicalLangStatementR6.linearFrobenius F L n g)=
    FiniteClassicalLangStatementR6.linearFrobenius F L n (action F L n p x g)
  rw [action_apply,action_apply,map_mul,map_mul,map_inv,hl,hp]

theorem scalar_trivial (z : Fˣ) :
    action F L n p
      ⟨StandardLinearRegularExtensionR8.regular F n p (GeneralLinearGroup.scalar (Fin n) z),rfl⟩=1 := by
  rw [action_regular]
  have he : unitEmbedding (algebraMap F L) (GeneralLinearGroup.scalar (Fin n) z)=
      GeneralLinearGroup.scalar (Fin n) (Units.map (algebraMap F L).toMonoidHom z) :=
    GeneralLinearGroup.map_scalar (algebraMap F L) z
  rw [he]
  exact ClassicalBlockInnerGeometryR7.conj_scalar (Fin n) L _
end Linear

namespace Unitary
open StandardUnitaryKernelAlgebraicActionR8 CenteredStandardUnitaryGroupR3
variable (F K L : Type) [Field F] [Finite F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K=2) (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
  (f : ℕ) (hq : Nat.card F=p^f) (e : K→ₐ[F]L)

theorem commutes_F (x : kernel F K hquad n p f) :
    Commute (action F K L hquad n p f hq e.toRingHom x) (StandardUnitaryFixedPointsR6.standardF F L n) := by
  have hl : StandardUnitaryFixedPointsR6.standardF F L n
      (unitEmbedding e.toRingHom x.val.left.val)=unitEmbedding e.toRingHom x.val.left.val :=
    (StandardUnitaryFixedPointsR6.equiv F L n K hquad e x.val.left).property
  have hp : ∀g, (if x.val.right=1 then StandardUnitaryFixedPointsR6.standardF F L n g
      else inverseTranspose (StandardUnitaryFixedPointsR6.standardF F L n g))=
        StandardUnitaryFixedPointsR6.standardF F L n (if x.val.right=1 then g else inverseTranspose g) := by
    intro g
    split_ifs
    · rfl
    · rw [StandardUnitaryFixedPointsR6.standardF_apply,StandardUnitaryFixedPointsR6.standardF_apply]
      apply Units.ext
      rfl
  apply MulEquiv.ext
  intro g
  change action F K L hquad n p f hq e.toRingHom x (StandardUnitaryFixedPointsR6.standardF F L n g)=
    StandardUnitaryFixedPointsR6.standardF F L n (action F K L hquad n p f hq e.toRingHom x g)
  rw [action_apply,action_apply,map_mul,map_mul,map_inv,hl,hp]

theorem scalar_trivial (z : CenteredUnitaryScalarCentralizerR3.normOneUnits F K hquad) :
    action F K L hquad n p f hq e.toRingHom
      ⟨StandardUnitaryRegularExtensionR8.regular F K hquad n p (RegularScalarKernelR8.Unitary.scalar F K hquad n z),
        by
          change UnitaryPreferredFieldQuotientR8.quotientMap F K hquad p f 1=1
          exact map_one _⟩=1 := by
  rw [action_regular]
  change MulAut.conj (unitEmbedding e.toRingHom (GeneralLinearGroup.scalar (Fin n) z.val))=1
  rw [show unitEmbedding e.toRingHom (GeneralLinearGroup.scalar (Fin n) z.val)=
    GeneralLinearGroup.scalar (Fin n) (Units.map e.toMonoidHom z.val) from GeneralLinearGroup.map_scalar e.toRingHom z.val]
  exact ClassicalBlockInnerGeometryR7.conj_scalar (Fin n) L _
end Unitary

end Feit.StandardKernelAlgebraicPropertiesR8
