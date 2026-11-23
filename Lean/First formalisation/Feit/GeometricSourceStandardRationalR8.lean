import Feit.GeometricSourceLinearTorusPairR7
import Feit.GeometricSourceUnitaryTorusPairR8
import Feit.StandardLinearFixedPointsR6
import Feit.StandardUnitaryFixedPointsR6

/-! Original SL/SU are literally the rational groups of the standard
whole-group data used by the constructed profile tori. The equivalences
retain the actual coefficient embeddings and require no Lang choice. -/
noncomputable section
open scoped Classical
namespace Feit.GeometricSourceStandardRationalR8
open Matrix ClassicalBlockRationalDLInterfaceR7 FiniteFieldFixedMatricesR3
open MatrixGraphFrobeniusR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n : ℕ) (hn : 0<n)

theorem linear_group_eq :
    rationalGroup F L (GeometricSourceLinearTorusPairR7.datum F L n hn) false =
      StandardLinearFixedPointsR6.fixedSL F L n := by
  have hF : matrixFrobenius F L n (Equiv.refl _) false =
      FiniteClassicalLangStatementR6.linearFrobenius F L n := by
    apply MulEquiv.ext
    intro g
    apply Units.ext
    rfl
  ext g
  change (GeneralLinearGroup.det g=1 ∧ matrixFrobenius F L n (Equiv.refl _) false g=g) ↔
    (FiniteClassicalLangStatementR6.linearFrobenius F L n g=g ∧ GeneralLinearGroup.det g=1)
  rw [hF]
  exact and_comm

def linearEquiv : SpecialLinearGroup (Fin n) F ≃*
    rationalGroup F L (GeometricSourceLinearTorusPairR7.datum F L n hn) false :=
  (StandardLinearFixedPointsR6.specialEquiv F L n).trans
    (MulEquiv.subgroupCongr (linear_group_eq F L n hn).symm)

@[simp] theorem linearEquiv_value (g : SpecialLinearGroup (Fin n) F) :
    (linearEquiv F L n hn g).val = unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL g) := rfl

theorem unitary_group_eq :
    rationalGroup F L (GeometricSourceUnitaryTorusPairR8.datum F L n hn) false =
      StandardUnitaryFixedPointsR6.fixedSU F L n := by
  have hF : matrixFrobenius F L n (Equiv.refl _) true =
      StandardUnitaryFixedPointsR6.standardF F L n := by
    apply MulEquiv.ext
    intro g
    rw [StandardUnitaryFixedPointsR6.standardF_apply]
    apply Units.ext
    rfl
  ext g
  change (GeneralLinearGroup.det g=1 ∧ matrixFrobenius F L n (Equiv.refl _) true g=g) ↔
    (StandardUnitaryFixedPointsR6.standardF F L n g=g ∧ GeneralLinearGroup.det g=1)
  rw [hF]
  exact and_comm

variable (K : Type) [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

def unitaryEquiv : CenteredStandardSpecialUnitaryR3.standardSU F K hquad n ≃*
    rationalGroup F L (GeometricSourceUnitaryTorusPairR8.datum F L n hn) false :=
  (StandardUnitaryFixedPointsR6.specialEquiv F L n K hquad e).trans
    (MulEquiv.subgroupCongr (unitary_group_eq F L n hn).symm)

@[simp] theorem unitaryEquiv_value (g : CenteredStandardSpecialUnitaryR3.standardSU F K hquad n) :
    (unitaryEquiv F L n hn K hquad e g).val = unitEmbedding e.toRingHom g.val := rfl

end Feit.GeometricSourceStandardRationalR8
