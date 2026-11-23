import Feit.SourceLinearRationalActionsR6
import Feit.FiniteHeisenbergIsomorphismR3

/-! The actual graph and field maps restrict to the determinant-one fixed
group and, through the SAME Lang solution, to the original standard SL.
Their inclusion squares agree with the previously constructed GL actions,
so the SAME rational determinant-one subgroup is preserved. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearRationalSpecialActionsR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open SourceLinearFrobeniusCentralizerR6 LangFixedTransporterR3
open SourceLinearRationalCentralizerR6
open ScalarLabelAllGraphWeightsR6 ScalarLabelWeightedSupportR6
open SourceLinearLangCoordinatesR6 SourceLinearRationalActionsR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=
    weight L (scalarFrobenius F L) d n lam x)

theorem graph_mem_sourceSpecial
    (g : GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    GeneralLinearCorrectedGraphR6.corrected _ L
      (ScalarLabelGraphPermutationR6.permutation L (scalarFrobenius F L) d n lam z.val hgraph) g∈
        sourceSpecial F L d n lam ↔g∈sourceSpecial F L d n lam := by
  simp only [sourceSpecial,Subgroup.mem_inf,MonoidHom.mem_ker,
    SourceLinearFrobeniusGraphR6.graph_mem_fixed_iff,
    GeneralLinearCorrectedGraphR6.corrected_determinant,inv_eq_one]

def graphSourceSpecial : MulAut (sourceSpecial F L d n lam) :=
  FiniteHeisenbergIsomorphismR3.restriction _ _
    (GeneralLinearCorrectedGraphR6.corrected _ L
      (ScalarLabelGraphPermutationR6.permutation L (scalarFrobenius F L) d n lam z.val hgraph))
    (graph_mem_sourceSpecial F L d n lam z hgraph)

def graphSpecial : MulAut (SpecialLinearGroup (Fin n) F) :=
  MulAut.congr (SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang)
    (graphSourceSpecial F L d n lam z hgraph)

theorem graphSpecial_toGL (g : SpecialLinearGroup (Fin n) F) :
    SpecialLinearGroup.toGL (graphSpecial F L d n lam hn hLang z hgraph g)=
      graphAction F L d n lam hn hLang z hgraph (SpecialLinearGroup.toGL g) := by
  obtain ⟨x,rfl⟩ := (SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang).surjective g
  change SpecialLinearGroup.toGL
    (SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang
      (graphSourceSpecial F L d n lam z hgraph
        ((SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang).symm
          (SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang x)))) = _
  rw [MulEquiv.symm_apply_apply]
  simp only [SourceLinearLangChoiceR6.specialToStandard_inclusion]
  change SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang
    (toSourceFixed F L d n lam (graphSourceSpecial F L d n lam z hgraph x)) =
      SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang
        (SourceLinearFrobeniusGraphR6.graphOnFixed F L d n lam z hgraph
          ((SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang).symm
            (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang
              (toSourceFixed F L d n lam x))))
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem graphSpecial_mem (g : SpecialLinearGroup (Fin n) F) :
    graphSpecial F L d n lam hn hLang z hgraph g∈rationalSL F L d n lam hn hLang ↔
      g∈rationalSL F L d n lam hn hLang := by
  rw [rationalSL_eq_comap]
  change SpecialLinearGroup.toGL (graphSpecial F L d n lam hn hLang z hgraph g)∈
    rationalGL F L d n lam hn hLang ↔SpecialLinearGroup.toGL g∈
      rationalGL F L d n lam hn hLang
  rw [graphSpecial_toGL]
  exact graph_mem F L d n lam hn hLang z hgraph _

variable (sigma : L ≃+* L) (c : fixedTorus (scalarFrobenius F L) 1)
  (hfield : ∀x,weight L (scalarFrobenius F L) d n lam
    (c.val*ScalarLabelFieldCentralizerR6.unitAction L sigma x)=weight L (scalarFrobenius F L) d n lam x)

theorem field_determinant
    (g : GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    GeneralLinearGroup.det
      (ScalarLabelFieldCentralizerR6.corrected L (scalarFrobenius F L) d n lam sigma c.val hfield g)=
        Units.map sigma.toMonoidHom (GeneralLinearGroup.det g) := by
  apply Units.ext
  change (Matrix.reindex
    (ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) d n lam sigma c.val hfield)
    (ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) d n lam sigma c.val hfield)
    (g.val.map sigma)).det = sigma g.val.det
  rw [Matrix.det_reindex_self]
  exact sigma.toRingHom.map_det g.val |>.symm

theorem field_mem_sourceSpecial
    (g : GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    ScalarLabelFieldCentralizerR6.corrected L (scalarFrobenius F L) d n lam sigma c.val hfield g∈
      sourceSpecial F L d n lam ↔g∈sourceSpecial F L d n lam := by
  simp only [sourceSpecial,Subgroup.mem_inf,MonoidHom.mem_ker,
    SourceLinearFrobeniusFieldR6.field_mem_fixed_iff,field_determinant]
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
    (ScalarLabelFieldCentralizerR6.corrected L (scalarFrobenius F L) d n lam sigma c.val hfield)
    (field_mem_sourceSpecial F L d n lam sigma c hfield)

def fieldSpecial : MulAut (SpecialLinearGroup (Fin n) F) :=
  MulAut.congr (SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang)
    (fieldSourceSpecial F L d n lam sigma c hfield)

theorem fieldSpecial_toGL (g : SpecialLinearGroup (Fin n) F) :
    SpecialLinearGroup.toGL (fieldSpecial F L d n lam hn hLang sigma c hfield g)=
      fieldAction F L d n lam hn hLang sigma c hfield (SpecialLinearGroup.toGL g) := by
  obtain ⟨x,rfl⟩ := (SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang).surjective g
  change SpecialLinearGroup.toGL
    (SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang
      (fieldSourceSpecial F L d n lam sigma c hfield
        ((SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang).symm
          (SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang x)))) = _
  rw [MulEquiv.symm_apply_apply]
  simp only [SourceLinearLangChoiceR6.specialToStandard_inclusion]
  change SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang
    (toSourceFixed F L d n lam (fieldSourceSpecial F L d n lam sigma c hfield x)) =
      SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang
        (SourceLinearFrobeniusFieldR6.fieldOnFixed F L d n lam sigma c hfield
          ((SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang).symm
            (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang
              (toSourceFixed F L d n lam x))))
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem fieldSpecial_mem (g : SpecialLinearGroup (Fin n) F) :
    fieldSpecial F L d n lam hn hLang sigma c hfield g∈rationalSL F L d n lam hn hLang ↔
      g∈rationalSL F L d n lam hn hLang := by
  rw [rationalSL_eq_comap]
  change SpecialLinearGroup.toGL (fieldSpecial F L d n lam hn hLang sigma c hfield g)∈
    rationalGL F L d n lam hn hLang ↔SpecialLinearGroup.toGL g∈
      rationalGL F L d n lam hn hLang
  rw [fieldSpecial_toGL]
  exact field_mem F L d n lam hn hLang sigma c hfield _

end Feit.SourceLinearRationalSpecialActionsR6
