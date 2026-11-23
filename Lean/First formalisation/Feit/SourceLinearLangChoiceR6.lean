import Feit.SourceLinearLangCoordinatesR6

/-! The registered universal positive-rank GL Lang statement supplies the
actual witness for the SAME original source permutation. All coordinate,
determinant and inclusion claims are then the already proved given-witness
identities. No SL or arbitrary-Levi Lang statement is used. -/

noncomputable section
open scoped Classical
namespace Feit.SourceLinearLangChoiceR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open SourceLinearFrobeniusCentralizerR6 LangFixedTransporterR3
open SourceLinearFixedReindexR6 FiniteClassicalLangStatementR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) :=
  Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
  (hn : 0 < n) (hLang : LinearStatement F L)

def conjugator : GeneralLinearGroup (Fin n) L :=
  Classical.choose (hLang n hn (permutation F L d n lam))

theorem conjugator_spec :
    (conjugator F L d n lam hn hLang)⁻¹ *
        linearFrobenius F L n (conjugator F L d n lam hn hLang) = permutation F L d n lam :=
  Classical.choose_spec (hLang n hn (permutation F L d n lam))

def fixedToStandard : fixedSubgroup (corrected F L d n lam) ≃*
    GeneralLinearGroup (Fin n) F :=
  SourceLinearLangCoordinatesR6.fixedToStandard F L d n lam
    (conjugator F L d n lam hn hLang) (conjugator_spec F L d n lam hn hLang)

def specialToStandard : SourceLinearLangCoordinatesR6.sourceSpecial F L d n lam ≃*
    SpecialLinearGroup (Fin n) F :=
  SourceLinearLangCoordinatesR6.specialToStandard F L d n lam
    (conjugator F L d n lam hn hLang) (conjugator_spec F L d n lam hn hLang)

def sourcePoint : GeneralLinearGroup (Fin n) F :=
  SourceLinearLangCoordinatesR6.sourcePoint F L d n lam
    (conjugator F L d n lam hn hLang) (conjugator_spec F L d n lam hn hLang)

theorem fixedToStandard_embedding (g : fixedSubgroup (corrected F L d n lam)) :
    FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)
      (fixedToStandard F L d n lam hn hLang g) =
        conjugator F L d n lam hn hLang * reindexGL F L d n lam g.val *
          (conjugator F L d n lam hn hLang)⁻¹ :=
  SourceLinearLangCoordinatesR6.fixedToStandard_embedding F L d n lam
    (conjugator F L d n lam hn hLang) (conjugator_spec F L d n lam hn hLang) g

theorem fixedToStandard_det (g : fixedSubgroup (corrected F L d n lam)) :
    algebraMap F L (fixedToStandard F L d n lam hn hLang g).val.det = g.val.val.det :=
  SourceLinearLangCoordinatesR6.fixedToStandard_det F L d n lam
    (conjugator F L d n lam hn hLang) (conjugator_spec F L d n lam hn hLang) g

theorem specialToStandard_inclusion (g : SourceLinearLangCoordinatesR6.sourceSpecial F L d n lam) :
    SpecialLinearGroup.toGL (specialToStandard F L d n lam hn hLang g) =
      fixedToStandard F L d n lam hn hLang (SourceLinearLangCoordinatesR6.toSourceFixed F L d n lam g) :=
  SourceLinearLangCoordinatesR6.specialToStandard_toGL F L d n lam
    (conjugator F L d n lam hn hLang) (conjugator_spec F L d n lam hn hLang) g

theorem specialToStandard_embedding (g : SourceLinearLangCoordinatesR6.sourceSpecial F L d n lam) :
    FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)
      (SpecialLinearGroup.toGL (specialToStandard F L d n lam hn hLang g)) =
        conjugator F L d n lam hn hLang * reindexGL F L d n lam g.val *
          (conjugator F L d n lam hn hLang)⁻¹ :=
  SourceLinearLangCoordinatesR6.specialToStandard_embedding F L d n lam
    (conjugator F L d n lam hn hLang) (conjugator_spec F L d n lam hn hLang) g

theorem sourcePoint_embedding :
    FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L) (sourcePoint F L d n lam hn hLang) =
      conjugator F L d n lam hn hLang *
        reindexGL F L d n lam (matrix L (scalarFrobenius F L) d n lam) *
          (conjugator F L d n lam hn hLang)⁻¹ :=
  SourceLinearLangCoordinatesR6.sourcePoint_embedding F L d n lam
    (conjugator F L d n lam hn hLang) (conjugator_spec F L d n lam hn hLang)

end Feit.SourceLinearLangChoiceR6
