import Feit.SourceUnitaryRationalSubgroupR6
import Feit.SourceUnitaryLangActionsR6

/-! The original all-pair weights give actual rational GU/SU subgroups
through the SAME registered-Lang solution. Corrected Frobenius stability,
the original full projective centralizer containment and graph/field image
preservation are proved from the actual source weight construction.
No rational properness, determinant-surjectivity or Levi assertion. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryRationalGraphSubgroupR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryFrobeniusCentralizerR6 LangFixedTransporterR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open ScalarLabelAllGraphWeightsR6 ScalarLabelWeightedSupportR6
open SourceUnitaryRationalSubgroupR6 SubgroupCoordinateSquareR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type*) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=
    weight L (inverseFrobenius F L) d n lam x)

def subgroupL : Subgroup (standardGU F K hquad n) :=
  rationalL F L d n lam hn hLang K hquad e (sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph)

def subgroupM : Subgroup (standardSU F K hquad n) :=
  rationalM F L d n lam hn hLang K hquad e (sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph)

theorem subgroupM_eq_comap :
    subgroupM F L d n lam hn hLang K hquad e z hgraph =
      (subgroupL F L d n lam hn hLang K hquad e z hgraph).comap (toGU F K hquad n) :=
  rationalM_eq_comap F L d n lam hn hLang K hquad e _

theorem source_frobenius_stable
    (g : GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :
    corrected F L d n lam g∈GeneralLinearWeightCentralizerR6.centralizer _
      (sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) L ↔
    g∈GeneralLinearWeightCentralizerR6.centralizer _
      (sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) L :=
  SourceUnitaryFrobeniusCentralizerR6.preserves_centralizer F L d n lam z.val hgraph g

theorem source_fullCentralizer_le :
    (FullProjectiveCentralizerR6.fullCentralizer L _
      (matrix L (inverseFrobenius F L) d n lam)).comap
        (fixedSubgroup (corrected F L d n lam)).subtype ≤
      sourceSubgroup F L d n lam (sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) := by
  intro g hg
  exact ScalarLabelAllGraphWeightsR6.fullCentralizer_le L (inverseFrobenius F L) d n lam z.val hgraph hg

theorem fullCentralizer_image_le :
    ((FullProjectiveCentralizerR6.fullCentralizer L _
      (matrix L (inverseFrobenius F L) d n lam)).comap
        (fixedSubgroup (corrected F L d n lam)).subtype).map
          (SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e).toMonoidHom ≤
      subgroupL F L d n lam hn hLang K hquad e z hgraph :=
  Subgroup.map_mono (source_fullCentralizer_le F L d n lam z hgraph)

def graphAction : MulAut (standardGU F K hquad n) :=
  SourceUnitaryLangActionsR6.graph F L d n lam K hquad e
    (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang)
    (SourceUnitaryLangDescentR6.solution_equation F L d n lam hn hLang) z hgraph

theorem graph_mem (g : standardGU F K hquad n) :
    graphAction F L d n lam hn hLang K hquad e z hgraph g∈subgroupL F L d n lam hn hLang K hquad e z hgraph ↔
      g∈subgroupL F L d n lam hn hLang K hquad e z hgraph := by
  apply image_automorphism_mem (SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e)
    (sourceSubgroup F L d n lam (sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph))
    (SourceUnitaryFrobeniusGraphR6.graphOnFixed F L d n lam z hgraph)
  intro x
  exact ScalarLabelAllGraphCocharacterR6.graph_preserves_centralizer L (inverseFrobenius F L)
    d n lam z.val hgraph L x.val

variable (sigma : L ≃+* L) (c : fixedTorus (inverseFrobenius F L) 1)
  (hfield : ∀x,weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelFieldCentralizerR6.unitAction L sigma x)=weight L (inverseFrobenius F L) d n lam x)

def fieldAction : MulAut (standardGU F K hquad n) :=
  SourceUnitaryLangActionsR6.field F L d n lam K hquad e
    (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang)
    (SourceUnitaryLangDescentR6.solution_equation F L d n lam hn hLang) sigma c hfield

theorem field_mem (g : standardGU F K hquad n) :
    fieldAction F L d n lam hn hLang K hquad e sigma c hfield g∈subgroupL F L d n lam hn hLang K hquad e z hgraph ↔
      g∈subgroupL F L d n lam hn hLang K hquad e z hgraph := by
  apply image_automorphism_mem (SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e)
    (sourceSubgroup F L d n lam (sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph))
    (SourceUnitaryFrobeniusFieldR6.fieldOnFixed F L d n lam sigma c hfield)
  intro x
  exact ScalarLabelFieldCentralizerR6.preserves_centralizer L (inverseFrobenius F L)
    d n lam sigma c.val hfield z.val hgraph x.val

end Feit.SourceUnitaryRationalGraphSubgroupR6
