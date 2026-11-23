import Feit.SourceUnitaryLangCoordinatesR6

/-! With the same explicit actual Lang solution as the coordinate theorem,
the genuine graph/field automorphisms act on standard GU. Their image of the
SAME source point is the original degree-one scalar multiple, and their
matrix squares retain that same solution. No solution existence is assumed
as literature, and these transported actions are not identified with a
preferred uncorrected coefficient/graph action on standard GU. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLangActionsR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryFrobeniusCentralizerR6 LangFixedTransporterR3
open SourceUnitaryFixedReindexR6 StandardUnitaryFixedPointsR6
open SourceUnitaryLangCoordinatesR6 CenteredStandardUnitaryGroupR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) :=
  Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)
  (K : Type*) [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (h : GeneralLinearGroup (Fin n) L)
  (hLang : h⁻¹*standardF F L n h=permutation F L d n lam)

theorem reindexGL_scalar (c : Lˣ) :
    reindexGL F L d n lam (GeneralLinearGroup.scalar _ c) =
      GeneralLinearGroup.scalar (Fin n) c := by
  apply Units.ext
  ext i j
  simp [reindexGL,Matrix.reindexRingEquiv,Matrix.reindex_apply,
    Matrix.GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply,
    (indexEquiv F L d n lam).symm.injective.eq_iff]

def scalarPoint : fixedTorus (inverseFrobenius F L) 1 →* standardGU F K hquad n :=
  (fixedToStandard F L d n lam K hquad e h hLang).toMonoidHom.comp
    (SourceUnitaryFixedSourcePointR6.scalarHom F L d n lam)

theorem scalarPoint_embedding (c : fixedTorus (inverseFrobenius F L) 1) :
    FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom
      (scalarPoint F L d n lam K hquad e h hLang c).val =
        GeneralLinearGroup.scalar (Fin n) c.val := by
  change FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom
    (fixedToStandard F L d n lam K hquad e h hLang
      (SourceUnitaryFixedSourcePointR6.scalarHom F L d n lam c)).val = _
  rw [fixedToStandard_embedding,SourceUnitaryFixedSourcePointR6.scalarHom_val,reindexGL_scalar]
  rw [← GeneralLinearGroup.scalar_commute c.val h]
  simp only [mul_assoc,mul_inv_cancel,mul_one]

variable (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀ x, ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) d n lam
    (z.val*x⁻¹)=ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) d n lam x)

def graph : MulAut (standardGU F K hquad n) :=
  MulAut.congr (fixedToStandard F L d n lam K hquad e h hLang)
    (SourceUnitaryFrobeniusGraphR6.graphOnFixed F L d n lam z hgraph)

theorem graph_coordinate (g : fixedSubgroup (corrected F L d n lam)) :
    graph F L d n lam K hquad e h hLang z hgraph
      (fixedToStandard F L d n lam K hquad e h hLang g) =
        fixedToStandard F L d n lam K hquad e h hLang
          (SourceUnitaryFrobeniusGraphR6.graphOnFixed F L d n lam z hgraph g) := by
  change fixedToStandard F L d n lam K hquad e h hLang
    (SourceUnitaryFrobeniusGraphR6.graphOnFixed F L d n lam z hgraph
      ((fixedToStandard F L d n lam K hquad e h hLang).symm
        (fixedToStandard F L d n lam K hquad e h hLang g))) = _
  rw [MulEquiv.symm_apply_apply]

theorem graph_sourcePoint :
    graph F L d n lam K hquad e h hLang z hgraph
      (sourcePoint F L d n lam K hquad e h hLang) =
        scalarPoint F L d n lam K hquad e h hLang z⁻¹*
          sourcePoint F L d n lam K hquad e h hLang := by
  change graph F L d n lam K hquad e h hLang z hgraph
    (fixedToStandard F L d n lam K hquad e h hLang
      (SourceUnitaryFixedSourcePointR6.sourcePoint F L d n lam)) = _
  rw [graph_coordinate,SourceUnitaryFixedSourcePointR6.graph_sourcePoint,map_mul]
  rfl

theorem graph_embedding (g : fixedSubgroup (corrected F L d n lam)) :
    FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom
      (graph F L d n lam K hquad e h hLang z hgraph
        (fixedToStandard F L d n lam K hquad e h hLang g)).val =
      h*reindexGL F L d n lam
        (GeneralLinearCorrectedGraphR6.corrected _ L
          (ScalarLabelGraphPermutationR6.permutation L (inverseFrobenius F L) d n lam z.val hgraph)
            g.val)*h⁻¹ := by
  rw [graph_coordinate,fixedToStandard_embedding]
  rfl

variable (sigma : L ≃+* L) (c : fixedTorus (inverseFrobenius F L) 1)
  (hfield : ∀ x, ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelFieldCentralizerR6.unitAction L sigma x)=
      ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) d n lam x)

def field : MulAut (standardGU F K hquad n) :=
  MulAut.congr (fixedToStandard F L d n lam K hquad e h hLang)
    (SourceUnitaryFrobeniusFieldR6.fieldOnFixed F L d n lam sigma c hfield)

theorem field_coordinate (g : fixedSubgroup (corrected F L d n lam)) :
    field F L d n lam K hquad e h hLang sigma c hfield
      (fixedToStandard F L d n lam K hquad e h hLang g) =
        fixedToStandard F L d n lam K hquad e h hLang
          (SourceUnitaryFrobeniusFieldR6.fieldOnFixed F L d n lam sigma c hfield g) := by
  change fixedToStandard F L d n lam K hquad e h hLang
    (SourceUnitaryFrobeniusFieldR6.fieldOnFixed F L d n lam sigma c hfield
      ((fixedToStandard F L d n lam K hquad e h hLang).symm
        (fixedToStandard F L d n lam K hquad e h hLang g))) = _
  rw [MulEquiv.symm_apply_apply]

theorem field_sourcePoint :
    field F L d n lam K hquad e h hLang sigma c hfield
      (sourcePoint F L d n lam K hquad e h hLang) =
        scalarPoint F L d n lam K hquad e h hLang c⁻¹*
          sourcePoint F L d n lam K hquad e h hLang := by
  change field F L d n lam K hquad e h hLang sigma c hfield
    (fixedToStandard F L d n lam K hquad e h hLang
      (SourceUnitaryFixedSourcePointR6.sourcePoint F L d n lam)) = _
  rw [field_coordinate,SourceUnitaryFixedSourcePointR6.field_sourcePoint,map_mul]
  rfl

theorem field_embedding (g : fixedSubgroup (corrected F L d n lam)) :
    FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom
      (field F L d n lam K hquad e h hLang sigma c hfield
        (fixedToStandard F L d n lam K hquad e h hLang g)).val =
      h*reindexGL F L d n lam
        (ScalarLabelFieldCentralizerR6.corrected L (inverseFrobenius F L) d n lam sigma c.val hfield
          g.val)*h⁻¹ := by
  rw [field_coordinate,fixedToStandard_embedding]
  rfl

end Feit.SourceUnitaryLangActionsR6
