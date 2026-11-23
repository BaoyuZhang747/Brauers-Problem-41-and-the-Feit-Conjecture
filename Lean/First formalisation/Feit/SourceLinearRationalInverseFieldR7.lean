import Feit.SourceLinearRationalCentralizerR6
import Feit.SourceLinearRationalSpecialActionsR6
import Feit.SourceLinearFrobeniusInverseFieldR7

/-! Actual inverse-field and field corrections act on the SAME descended
GL/SL full-orbit subgroups. All inclusion and source-point comparisons use
the same chosen Lang solution. Combined invariance is used directly; no
separate graph fixedness or preferred standard-action identification. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearRationalInverseFieldR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open SourceLinearFrobeniusCentralizerR6 LangFixedTransporterR3
open ScalarLabelWeightedSupportR6 ScalarLabelOrbitWeightsR6
open SourceLinearLangCoordinatesR6 SourceLinearRationalCentralizerR6
open SourceLinearFrobeniusInverseFieldR7 SubgroupCoordinateSquareR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (sigma : L ≃+* L) (c : fixedTorus (scalarFrobenius F L) 1)
  (hinv : ∀x,weight L (scalarFrobenius F L) d n lam
    (c.val*ScalarLabelInverseFieldR6.inverseUnitAction L sigma x)=weight L (scalarFrobenius F L) d n lam x)

theorem determinant (g:GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    GeneralLinearGroup.det (ScalarLabelInverseFieldR6.corrected L (scalarFrobenius F L) d n lam sigma c.val hinv g)=
      (Units.map sigma.toMonoidHom (GeneralLinearGroup.det g))⁻¹ := by
  apply Units.ext
  change (Matrix.reindex
    (ScalarLabelInverseFieldR6.inverseIndex L (scalarFrobenius F L) d n lam sigma c.val hinv)
    (ScalarLabelInverseFieldR6.inverseIndex L (scalarFrobenius F L) d n lam sigma c.val hinv)
    (g.inv.map sigma).transpose).det = _
  rw [Matrix.det_reindex_self,Matrix.det_transpose]
  exact (sigma.toRingHom.map_det g.inv).symm

theorem mem_sourceSpecial_iff (g:GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    ScalarLabelInverseFieldR6.corrected L (scalarFrobenius F L) d n lam sigma c.val hinv g∈
      sourceSpecial F L d n lam ↔g∈sourceSpecial F L d n lam := by
  simp only [sourceSpecial,Subgroup.mem_inf,MonoidHom.mem_ker,
    SourceLinearFrobeniusInverseFieldR7.mem_fixed_iff,determinant,inv_eq_one]
  have hd : Units.map sigma.toMonoidHom (GeneralLinearGroup.det g)=1 ↔GeneralLinearGroup.det g=1 := by
    change (Units.mapEquiv sigma.toMulEquiv) (GeneralLinearGroup.det g)=1 ↔_
    constructor
    · intro hh
      exact (Units.mapEquiv sigma.toMulEquiv).injective (hh.trans (map_one _).symm)
    · intro hh
      rw [hh,map_one]
  rw [hd]

def actionSourceSpecial : MulAut (sourceSpecial F L d n lam) :=
  FiniteHeisenbergIsomorphismR3.restriction _ _
    (ScalarLabelInverseFieldR6.corrected L (scalarFrobenius F L) d n lam sigma c.val hinv)
    (mem_sourceSpecial_iff F L d n lam sigma c hinv)

def action : MulAut (GeneralLinearGroup (Fin n) F) :=
  MulAut.congr (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang)
    (actionOnFixed F L d n lam sigma c hinv)

def specialAction : MulAut (SpecialLinearGroup (Fin n) F) :=
  MulAut.congr (SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang)
    (actionSourceSpecial F L d n lam sigma c hinv)

theorem specialAction_toGL (g:SpecialLinearGroup (Fin n) F) :
    SpecialLinearGroup.toGL (specialAction F L d n lam hn hLang sigma c hinv g)=
      action F L d n lam hn hLang sigma c hinv (SpecialLinearGroup.toGL g) := by
  obtain ⟨x,rfl⟩ := (SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang).surjective g
  change SpecialLinearGroup.toGL
    (SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang
      (actionSourceSpecial F L d n lam sigma c hinv
        ((SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang).symm
          (SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang x)))) = _
  rw [MulEquiv.symm_apply_apply]
  simp only [SourceLinearLangChoiceR6.specialToStandard_inclusion]
  change SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang
    (toSourceFixed F L d n lam (actionSourceSpecial F L d n lam sigma c hinv x)) =
      SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang
        (actionOnFixed F L d n lam sigma c hinv
          ((SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang).symm
            (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang (toSourceFixed F L d n lam x))))
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem action_coordinate (g:fixedSubgroup (corrected F L d n lam)) :
    action F L d n lam hn hLang sigma c hinv
      (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang g)=
        SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang
          (actionOnFixed F L d n lam sigma c hinv g) := by
  change SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang
    (actionOnFixed F L d n lam sigma c hinv
      ((SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang).symm
        (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang g))) = _
  rw [MulEquiv.symm_apply_apply]

theorem sourcePoint_action : action F L d n lam hn hLang sigma c hinv
    (SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang)=
      SourceLinearRationalActionsR6.scalarPoint F L d n lam hn hLang c⁻¹*
          SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang := by
  change action F L d n lam hn hLang sigma c hinv
    (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang
      (SourceLinearFixedSourcePointR6.sourcePoint F L d n lam)) = _
  rw [action_coordinate,SourceLinearFrobeniusInverseFieldR7.action_sourcePoint,map_mul]
  rfl

theorem action_mem (g:GeneralLinearGroup (Fin n) F) :
    action F L d n lam hn hLang sigma c hinv g∈rationalGL F L d n lam hn hLang ↔
      g∈rationalGL F L d n lam hn hLang := by
  apply image_automorphism_mem (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang)
    (sourceCentralizer F L d n lam)
    (actionOnFixed F L d n lam sigma c hinv)
  intro x
  exact ScalarLabelInverseFieldR6.preserves_centralizer L (scalarFrobenius F L) d n lam sigma c.val hinv L sigma x.val

theorem specialAction_mem (g:SpecialLinearGroup (Fin n) F) :
    specialAction F L d n lam hn hLang sigma c hinv g∈rationalSL F L d n lam hn hLang ↔
      g∈rationalSL F L d n lam hn hLang := by
  rw [rationalSL_eq_comap]
  change SpecialLinearGroup.toGL (specialAction F L d n lam hn hLang sigma c hinv g)∈
    rationalGL F L d n lam hn hLang ↔SpecialLinearGroup.toGL g∈rationalGL F L d n lam hn hLang
  rw [specialAction_toGL]
  exact action_mem F L d n lam hn hLang sigma c hinv _

end Feit.SourceLinearRationalInverseFieldR7
