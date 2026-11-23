import Feit.SourceUnitaryRationalGraphSubgroupR6
import Feit.FiniteHeisenbergIsomorphismR3

/-! The actual graph and field maps restrict to the determinant-one fixed
group and, through the SAME Lang solution, to the original standard SU.
Their inclusion squares agree with the previously constructed GU actions,
so the SAME rational determinant-one subgroup is preserved. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryRationalSpecialActionsR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryFrobeniusCentralizerR6 LangFixedTransporterR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open ScalarLabelAllGraphWeightsR6 ScalarLabelWeightedSupportR6
open SourceUnitaryLangCoordinatesR6 SourceUnitaryRationalGraphSubgroupR6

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

theorem graph_mem_sourceSpecial
    (g : GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :
    GeneralLinearCorrectedGraphR6.corrected _ L
      (ScalarLabelGraphPermutationR6.permutation L (inverseFrobenius F L) d n lam z.val hgraph) g∈
        sourceSpecial F L d n lam ↔g∈sourceSpecial F L d n lam := by
  simp only [sourceSpecial,Subgroup.mem_inf,MonoidHom.mem_ker,
    SourceUnitaryFrobeniusGraphR6.graph_mem_fixed_iff,
    GeneralLinearCorrectedGraphR6.corrected_determinant,inv_eq_one]

def graphSourceSpecial : MulAut (sourceSpecial F L d n lam) :=
  FiniteHeisenbergIsomorphismR3.restriction _ _
    (GeneralLinearCorrectedGraphR6.corrected _ L
      (ScalarLabelGraphPermutationR6.permutation L (inverseFrobenius F L) d n lam z.val hgraph))
    (graph_mem_sourceSpecial F L d n lam z hgraph)

def graphSpecial : MulAut (standardSU F K hquad n) :=
  MulAut.congr (SourceUnitaryLangDescentR6.specialEquiv F L d n lam hn hLang K hquad e)
    (graphSourceSpecial F L d n lam z hgraph)

theorem graphSpecial_toGU (g : standardSU F K hquad n) :
    toGU F K hquad n (graphSpecial F L d n lam hn hLang K hquad e z hgraph g)=
      graphAction F L d n lam hn hLang K hquad e z hgraph (toGU F K hquad n g) := by
  obtain ⟨x,rfl⟩ := (SourceUnitaryLangDescentR6.specialEquiv F L d n lam hn hLang K hquad e).surjective g
  change toGU F K hquad n
    (SourceUnitaryLangDescentR6.specialEquiv F L d n lam hn hLang K hquad e
      (graphSourceSpecial F L d n lam z hgraph
        ((SourceUnitaryLangDescentR6.specialEquiv F L d n lam hn hLang K hquad e).symm
          (SourceUnitaryLangDescentR6.specialEquiv F L d n lam hn hLang K hquad e x)))) = _
  rw [MulEquiv.symm_apply_apply]
  change SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e
    (toSourceFixed F L d n lam (graphSourceSpecial F L d n lam z hgraph x)) =
      SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e
        (SourceUnitaryFrobeniusGraphR6.graphOnFixed F L d n lam z hgraph
          ((SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e).symm
            (SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e
              (toSourceFixed F L d n lam x))))
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem graphSpecial_mem (g : standardSU F K hquad n) :
    graphSpecial F L d n lam hn hLang K hquad e z hgraph g∈subgroupM F L d n lam hn hLang K hquad e z hgraph ↔
      g∈subgroupM F L d n lam hn hLang K hquad e z hgraph := by
  rw [subgroupM_eq_comap]
  change toGU F K hquad n (graphSpecial F L d n lam hn hLang K hquad e z hgraph g)∈
    subgroupL F L d n lam hn hLang K hquad e z hgraph ↔toGU F K hquad n g∈
      subgroupL F L d n lam hn hLang K hquad e z hgraph
  rw [graphSpecial_toGU]
  exact graph_mem F L d n lam hn hLang K hquad e z hgraph _

variable (sigma : L ≃+* L) (c : fixedTorus (inverseFrobenius F L) 1)
  (hfield : ∀x,weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelFieldCentralizerR6.unitAction L sigma x)=weight L (inverseFrobenius F L) d n lam x)

theorem field_determinant
    (g : GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :
    GeneralLinearGroup.det
      (ScalarLabelFieldCentralizerR6.corrected L (inverseFrobenius F L) d n lam sigma c.val hfield g)=
        Units.map sigma.toMonoidHom (GeneralLinearGroup.det g) := by
  apply Units.ext
  change (Matrix.reindex
    (ScalarLabelFieldCentralizerR6.fieldIndex L (inverseFrobenius F L) d n lam sigma c.val hfield)
    (ScalarLabelFieldCentralizerR6.fieldIndex L (inverseFrobenius F L) d n lam sigma c.val hfield)
    (g.val.map sigma)).det = sigma g.val.det
  rw [Matrix.det_reindex_self]
  exact sigma.toRingHom.map_det g.val |>.symm

theorem field_mem_sourceSpecial
    (g : GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :
    ScalarLabelFieldCentralizerR6.corrected L (inverseFrobenius F L) d n lam sigma c.val hfield g∈
      sourceSpecial F L d n lam ↔g∈sourceSpecial F L d n lam := by
  simp only [sourceSpecial,Subgroup.mem_inf,MonoidHom.mem_ker,
    SourceUnitaryFrobeniusFieldR6.field_mem_fixed_iff,field_determinant]
  have hd : Units.map sigma.toMonoidHom (GeneralLinearGroup.det g)=1 ↔GeneralLinearGroup.det g=1 := by
    change (Units.mapEquiv sigma.toMulEquiv) (GeneralLinearGroup.det g)=1 ↔_
    constructor
    · intro hh
      exact (Units.mapEquiv sigma.toMulEquiv).injective (hh.trans (map_one _).symm)
    · intro hh
      rw [hh,map_one]
  rw [hd]

def fieldSourceSpecial : MulAut (sourceSpecial F L d n lam) :=
  FiniteHeisenbergIsomorphismR3.restriction _ _
    (ScalarLabelFieldCentralizerR6.corrected L (inverseFrobenius F L) d n lam sigma c.val hfield)
    (field_mem_sourceSpecial F L d n lam sigma c hfield)

def fieldSpecial : MulAut (standardSU F K hquad n) :=
  MulAut.congr (SourceUnitaryLangDescentR6.specialEquiv F L d n lam hn hLang K hquad e)
    (fieldSourceSpecial F L d n lam sigma c hfield)

theorem fieldSpecial_toGU (g : standardSU F K hquad n) :
    toGU F K hquad n (fieldSpecial F L d n lam hn hLang K hquad e sigma c hfield g)=
      fieldAction F L d n lam hn hLang K hquad e sigma c hfield (toGU F K hquad n g) := by
  obtain ⟨x,rfl⟩ := (SourceUnitaryLangDescentR6.specialEquiv F L d n lam hn hLang K hquad e).surjective g
  change toGU F K hquad n
    (SourceUnitaryLangDescentR6.specialEquiv F L d n lam hn hLang K hquad e
      (fieldSourceSpecial F L d n lam sigma c hfield
        ((SourceUnitaryLangDescentR6.specialEquiv F L d n lam hn hLang K hquad e).symm
          (SourceUnitaryLangDescentR6.specialEquiv F L d n lam hn hLang K hquad e x)))) = _
  rw [MulEquiv.symm_apply_apply]
  change SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e
    (toSourceFixed F L d n lam (fieldSourceSpecial F L d n lam sigma c hfield x)) =
      SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e
        (SourceUnitaryFrobeniusFieldR6.fieldOnFixed F L d n lam sigma c hfield
          ((SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e).symm
            (SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e
              (toSourceFixed F L d n lam x))))
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem fieldSpecial_mem (g : standardSU F K hquad n) :
    fieldSpecial F L d n lam hn hLang K hquad e sigma c hfield g∈subgroupM F L d n lam hn hLang K hquad e z hgraph ↔
      g∈subgroupM F L d n lam hn hLang K hquad e z hgraph := by
  rw [subgroupM_eq_comap]
  change toGU F K hquad n (fieldSpecial F L d n lam hn hLang K hquad e sigma c hfield g)∈
    subgroupL F L d n lam hn hLang K hquad e z hgraph ↔toGU F K hquad n g∈
      subgroupL F L d n lam hn hLang K hquad e z hgraph
  rw [fieldSpecial_toGU]
  exact field_mem F L d n lam hn hLang K hquad e z hgraph sigma c hfield _

end Feit.SourceUnitaryRationalSpecialActionsR6
