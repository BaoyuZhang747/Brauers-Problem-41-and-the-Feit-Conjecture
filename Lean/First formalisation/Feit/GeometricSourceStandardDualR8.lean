import Feit.GeometricSourceStandardRationalR8
import Feit.SourceLinearLangChoiceR6
import Feit.SourceUnitaryLangDescentR6
import Feit.SourceParameterReindexR7

/-! Original finite GL/GU map into the actual standard rational dual groups.
The SAME original Lang points define semisimple parameters there. No profile,
column formula or series membership is used. -/
noncomputable section
open scoped Classical
namespace Feit.GeometricSourceStandardDualR8
open Matrix ClassicalBlockRationalDLInterfaceR7 ProjectiveDiagonalCentralizerR6
open FiniteFieldFixedMatricesR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open SourceScalarDualOrbitsR5 ScalarLabelProjectiveCentralizerR6
open MatrixGraphFrobeniusR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n : ℕ) (hn : 0<n)

def linearMap : GeneralLinearGroup (Fin n) F →*
    rationalDual F L (GeometricSourceLinearTorusPairR7.datum F L n hn) false where
  toFun g := ⟨ProjGenLinGroup.mk (unitEmbedding (algebraMap F L) g), by
    exact ((GeometricSourceLinearTorusPairR7.datum F L n hn).projective_square _).trans
      (congrArg ProjGenLinGroup.mk (generalLinearFixedEquiv F L g).property)⟩
  map_one' := by
    apply Subtype.ext
    change ProjGenLinGroup.mk (unitEmbedding (algebraMap F L) 1)=1
    rw [map_one,map_one]
  map_mul' g h := by
    apply Subtype.ext
    change ProjGenLinGroup.mk (unitEmbedding (algebraMap F L) (g*h))=
      ProjGenLinGroup.mk (unitEmbedding (algebraMap F L) g)*
        ProjGenLinGroup.mk (unitEmbedding (algebraMap F L) h)
    rw [map_mul,map_mul]

@[simp] theorem linearMap_value (g : GeneralLinearGroup (Fin n) F) :
    (linearMap F L n hn g).val=ProjGenLinGroup.mk (unitEmbedding (algebraMap F L) g) := rfl

def linearParameter (alpha : ScalarLabels L (scalarFrobenius F L) (commonLevel n) n)
    (hLang : FiniteClassicalLangStatementR6.LinearStatement F L) :
    rationalDual F L (GeometricSourceLinearTorusPairR7.datum F L n hn) false :=
  linearMap F L n hn (SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang)

theorem linearParameter_semisimple
    (alpha : ScalarLabels L (scalarFrobenius F L) (commonLevel n) n)
    (hLang : FiniteClassicalLangStatementR6.LinearStatement F L) :
    semisimple F L (GeometricSourceLinearTorusPairR7.datum F L n hn)
      (linearParameter F L n hn alpha hLang).val := by
  letI : Fintype (FiniteTorusCharacterFourierR3.fixedTorus
      (scalarFrobenius F L) (commonLevel n)) := Fintype.ofFinite _
  refine ⟨SourceLinearLangChoiceR6.conjugator F L (commonLevel n) n alpha hn hLang,
    eigenvalue L (scalarFrobenius F L) (commonLevel n) n alpha ∘
      (SourceLinearFixedReindexR6.indexEquiv F L (commonLevel n) n alpha).symm, ?_⟩
  change ProjGenLinGroup.mk (unitEmbedding (algebraMap F L)
    (SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang))=_
  rw [SourceLinearLangChoiceR6.sourcePoint_embedding]
  exact congrArg (fun A => ProjGenLinGroup.mk
    (SourceLinearLangChoiceR6.conjugator F L (commonLevel n) n alpha hn hLang * A *
      (SourceLinearLangChoiceR6.conjugator F L (commonLevel n) n alpha hn hLang)⁻¹))
    (SourceParameterReindexR7.diagonal _ _ L
      (SourceLinearFixedReindexR6.indexEquiv F L (commonLevel n) n alpha)
      (eigenvalue L (scalarFrobenius F L) (commonLevel n) n alpha))

variable (K : Type) [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

def unitaryMap : CenteredStandardUnitaryGroupR3.standardGU F K hquad n →*
    rationalDual F L (GeometricSourceUnitaryTorusPairR8.datum F L n hn) false where
  toFun g := ⟨ProjGenLinGroup.mk (unitEmbedding e.toRingHom g.val), by
    apply ((GeometricSourceUnitaryTorusPairR8.datum F L n hn).projective_square _).trans
    apply congrArg ProjGenLinGroup.mk
    change inverseTranspose (coefficients (qFrobeniusEquiv F L) (unitEmbedding e.toRingHom g.val))=_
    exact (StandardUnitaryFixedPointsR6.standardF_apply F L n _).symm.trans
      (StandardUnitaryFixedPointsR6.equiv F L n K hquad e g).property⟩
  map_one' := by
    apply Subtype.ext
    change ProjGenLinGroup.mk (unitEmbedding e.toRingHom 1)=1
    rw [map_one,map_one]
  map_mul' g h := by
    apply Subtype.ext
    change ProjGenLinGroup.mk (unitEmbedding e.toRingHom (g.val*h.val))=
      ProjGenLinGroup.mk (unitEmbedding e.toRingHom g.val)*
        ProjGenLinGroup.mk (unitEmbedding e.toRingHom h.val)
    rw [map_mul,map_mul]

@[simp] theorem unitaryMap_value (g : CenteredStandardUnitaryGroupR3.standardGU F K hquad n) :
    (unitaryMap F L n hn K hquad e g).val=ProjGenLinGroup.mk (unitEmbedding e.toRingHom g.val) := rfl

def unitaryParameter (alpha : ScalarLabels L (inverseFrobenius F L) (commonLevel n) n)
    (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L) :
    rationalDual F L (GeometricSourceUnitaryTorusPairR8.datum F L n hn) false :=
  unitaryMap F L n hn K hquad e
    (SourceUnitaryLangDescentR6.sourcePoint F L (commonLevel n) n alpha hn hLang K hquad e)

theorem unitaryParameter_semisimple
    (alpha : ScalarLabels L (inverseFrobenius F L) (commonLevel n) n)
    (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L) :
    semisimple F L (GeometricSourceUnitaryTorusPairR8.datum F L n hn)
      (unitaryParameter F L n hn K hquad e alpha hLang).val := by
  letI : Fintype (FiniteTorusCharacterFourierR3.fixedTorus
      (inverseFrobenius F L) (commonLevel n)) := Fintype.ofFinite _
  refine ⟨SourceUnitaryLangDescentR6.solution F L (commonLevel n) n alpha hn hLang,
    eigenvalue L (inverseFrobenius F L) (commonLevel n) n alpha ∘
      (SourceUnitaryFixedReindexR6.indexEquiv F L (commonLevel n) n alpha).symm, ?_⟩
  change ProjGenLinGroup.mk (unitEmbedding e.toRingHom
    (SourceUnitaryLangDescentR6.sourcePoint F L (commonLevel n) n alpha hn hLang K hquad e).val)=_
  rw [SourceUnitaryLangDescentR6.sourcePoint_embedding]
  exact congrArg (fun A => ProjGenLinGroup.mk
    (SourceUnitaryLangDescentR6.solution F L (commonLevel n) n alpha hn hLang * A *
      (SourceUnitaryLangDescentR6.solution F L (commonLevel n) n alpha hn hLang)⁻¹))
    (SourceParameterReindexR7.diagonal _ _ L
      (SourceUnitaryFixedReindexR6.indexEquiv F L (commonLevel n) n alpha)
      (eigenvalue L (inverseFrobenius F L) (commonLevel n) n alpha))

end Feit.GeometricSourceStandardDualR8
