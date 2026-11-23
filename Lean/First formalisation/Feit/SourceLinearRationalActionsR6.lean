import Feit.SourceLinearFixedSourcePointR6
import Feit.SourceLinearRationalProjectiveR6
import Feit.ScalarLabelInverseFieldR6

/-! Genuine graph and coefficient actions on the ORIGINAL rational GL,
transported through the SAME chosen Lang solution. Their source-point
scalar laws and preservation of the SAME full-orbit subgroup are proved.
No preferred uncorrected field/graph action is silently identified with
these transported maps. The actual scalar-label invariances remain visible. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearRationalActionsR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open SourceLinearFrobeniusCentralizerR6 LangFixedTransporterR3
open SourceLinearFixedReindexR6 SourceLinearRationalCentralizerR6
open ScalarLabelWeightedSupportR6 FiniteClassicalLangStatementR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n) (hLang : LinearStatement F L)

def scalarPoint : fixedTorus (scalarFrobenius F L) 1 →* GeneralLinearGroup (Fin n) F :=
  (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang).toMonoidHom.comp
    (SourceLinearFixedSourcePointR6.scalarHom F L d n lam)

theorem scalarPoint_embedding (c : fixedTorus (scalarFrobenius F L) 1) :
    FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L) (scalarPoint F L d n lam hn hLang c) =
      GeneralLinearGroup.scalar (Fin n) c.val := by
  change FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)
    (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang
      (SourceLinearFixedSourcePointR6.scalarHom F L d n lam c)) = _
  rw [SourceLinearLangChoiceR6.fixedToStandard_embedding, SourceLinearFixedSourcePointR6.scalarHom_val,
    SourceLinearRationalProjectiveR6.reindex_scalar]
  rw [← GeneralLinearGroup.scalar_commute]
  simp only [mul_assoc, mul_inv_cancel, mul_one]

variable (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x, weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹) =
    weight L (scalarFrobenius F L) d n lam x)

def graphAction : MulAut (GeneralLinearGroup (Fin n) F) :=
  MulAut.congr (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang)
    (SourceLinearFrobeniusGraphR6.graphOnFixed F L d n lam z hgraph)

theorem graph_coordinate (g : fixedSubgroup (corrected F L d n lam)) :
    graphAction F L d n lam hn hLang z hgraph (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang g) =
      SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang
        (SourceLinearFrobeniusGraphR6.graphOnFixed F L d n lam z hgraph g) := by
  change SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang
    (SourceLinearFrobeniusGraphR6.graphOnFixed F L d n lam z hgraph
      ((SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang).symm
        (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang g))) = _
  rw [MulEquiv.symm_apply_apply]

theorem graph_sourcePoint :
    graphAction F L d n lam hn hLang z hgraph (SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang) =
      scalarPoint F L d n lam hn hLang z⁻¹ * SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang := by
  change graphAction F L d n lam hn hLang z hgraph
    (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang
      (SourceLinearFixedSourcePointR6.sourcePoint F L d n lam)) = _
  rw [graph_coordinate, SourceLinearFixedSourcePointR6.graph_sourcePoint, map_mul]
  rfl

theorem graph_preserves_source (g : fixedSubgroup (corrected F L d n lam)) :
    SourceLinearFrobeniusGraphR6.graphOnFixed F L d n lam z hgraph g ∈ sourceCentralizer F L d n lam ↔
      g ∈ sourceCentralizer F L d n lam := by
  apply WeightCentralizerGraphSemilinearR6.corrected_mem _ _ L _
  intro i j
  have he := ScalarLabelOrbitSemilinearR6.affine_fibers L (scalarFrobenius F L) d n lam
    (ScalarLabelInverseFieldR6.inverseUnitAction L (RingEquiv.refl L)) z.val hgraph i j
  exact he

theorem graph_mem (g : GeneralLinearGroup (Fin n) F) :
    graphAction F L d n lam hn hLang z hgraph g ∈ rationalGL F L d n lam hn hLang ↔
      g ∈ rationalGL F L d n lam hn hLang :=
  SubgroupCoordinateSquareR6.image_automorphism_mem
    (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang) (sourceCentralizer F L d n lam)
    (SourceLinearFrobeniusGraphR6.graphOnFixed F L d n lam z hgraph)
    (graph_preserves_source F L d n lam z hgraph) g

variable (sigma : L ≃+* L) (c : fixedTorus (scalarFrobenius F L) 1)
  (hfield : ∀x, weight L (scalarFrobenius F L) d n lam
    (c.val*ScalarLabelFieldCentralizerR6.unitAction L sigma x) = weight L (scalarFrobenius F L) d n lam x)

def fieldAction : MulAut (GeneralLinearGroup (Fin n) F) :=
  MulAut.congr (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang)
    (SourceLinearFrobeniusFieldR6.fieldOnFixed F L d n lam sigma c hfield)

theorem field_coordinate (g : fixedSubgroup (corrected F L d n lam)) :
    fieldAction F L d n lam hn hLang sigma c hfield (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang g) =
      SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang
        (SourceLinearFrobeniusFieldR6.fieldOnFixed F L d n lam sigma c hfield g) := by
  change SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang
    (SourceLinearFrobeniusFieldR6.fieldOnFixed F L d n lam sigma c hfield
      ((SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang).symm
        (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang g))) = _
  rw [MulEquiv.symm_apply_apply]

theorem field_sourcePoint :
    fieldAction F L d n lam hn hLang sigma c hfield (SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang) =
      scalarPoint F L d n lam hn hLang c⁻¹ * SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang := by
  change fieldAction F L d n lam hn hLang sigma c hfield
    (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang
      (SourceLinearFixedSourcePointR6.sourcePoint F L d n lam)) = _
  rw [field_coordinate, SourceLinearFixedSourcePointR6.field_sourcePoint, map_mul]
  rfl

theorem field_preserves_source (g : fixedSubgroup (corrected F L d n lam)) :
    SourceLinearFrobeniusFieldR6.fieldOnFixed F L d n lam sigma c hfield g ∈ sourceCentralizer F L d n lam ↔
      g ∈ sourceCentralizer F L d n lam :=
  ScalarLabelOrbitSemilinearR6.coefficients_GL L (scalarFrobenius F L) d n lam
    (ScalarLabelFieldCentralizerR6.unitAction L sigma) c.val hfield L sigma g.val

theorem field_mem (g : GeneralLinearGroup (Fin n) F) :
    fieldAction F L d n lam hn hLang sigma c hfield g ∈ rationalGL F L d n lam hn hLang ↔
      g ∈ rationalGL F L d n lam hn hLang :=
  SubgroupCoordinateSquareR6.image_automorphism_mem
    (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang) (sourceCentralizer F L d n lam)
    (SourceLinearFrobeniusFieldR6.fieldOnFixed F L d n lam sigma c hfield)
    (field_preserves_source F L d n lam sigma c hfield) g

end Feit.SourceLinearRationalActionsR6
