import Feit.SourceUnitaryRationalOrbitSubgroupR6
import Feit.SourceUnitaryRationalSpecialActionsR6
import Feit.SourceUnitaryFrobeniusInverseFieldR6

/-! Actual inverse-field and field corrections act on the SAME descended
GU/SU full-orbit subgroups. All inclusion and source-point comparisons use
the same chosen Lang solution. Combined invariance is used directly; no
separate graph fixedness or preferred standard-action identification. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryRationalInverseFieldR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryFrobeniusCentralizerR6 LangFixedTransporterR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open ScalarLabelWeightedSupportR6 ScalarLabelOrbitWeightsR6
open SourceUnitaryLangCoordinatesR6 SourceUnitaryRationalOrbitSubgroupR6
open SourceUnitaryFrobeniusInverseFieldR6 SubgroupCoordinateSquareR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type*) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (sigma : L ≃+* L) (c : fixedTorus (inverseFrobenius F L) 1)
  (hinv : ∀x,weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelInverseFieldR6.inverseUnitAction L sigma x)=weight L (inverseFrobenius F L) d n lam x)

theorem determinant (g:GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :
    GeneralLinearGroup.det (ScalarLabelInverseFieldR6.corrected L (inverseFrobenius F L) d n lam sigma c.val hinv g)=
      (Units.map sigma.toMonoidHom (GeneralLinearGroup.det g))⁻¹ := by
  apply Units.ext
  change (Matrix.reindex
    (ScalarLabelInverseFieldR6.inverseIndex L (inverseFrobenius F L) d n lam sigma c.val hinv)
    (ScalarLabelInverseFieldR6.inverseIndex L (inverseFrobenius F L) d n lam sigma c.val hinv)
    (g.inv.map sigma).transpose).det = _
  rw [Matrix.det_reindex_self,Matrix.det_transpose]
  exact (sigma.toRingHom.map_det g.inv).symm

theorem mem_sourceSpecial_iff (g:GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :
    ScalarLabelInverseFieldR6.corrected L (inverseFrobenius F L) d n lam sigma c.val hinv g∈
      sourceSpecial F L d n lam ↔g∈sourceSpecial F L d n lam := by
  simp only [sourceSpecial,Subgroup.mem_inf,MonoidHom.mem_ker,
    SourceUnitaryFrobeniusInverseFieldR6.mem_fixed_iff,determinant,inv_eq_one]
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
    (ScalarLabelInverseFieldR6.corrected L (inverseFrobenius F L) d n lam sigma c.val hinv)
    (mem_sourceSpecial_iff F L d n lam sigma c hinv)

def action : MulAut (standardGU F K hquad n) :=
  MulAut.congr (SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e)
    (actionOnFixed F L d n lam sigma c hinv)

def specialAction : MulAut (standardSU F K hquad n) :=
  MulAut.congr (SourceUnitaryLangDescentR6.specialEquiv F L d n lam hn hLang K hquad e)
    (actionSourceSpecial F L d n lam sigma c hinv)

theorem specialAction_toGU (g:standardSU F K hquad n) :
    toGU F K hquad n (specialAction F L d n lam hn hLang K hquad e sigma c hinv g)=
      action F L d n lam hn hLang K hquad e sigma c hinv (toGU F K hquad n g) := by
  obtain ⟨x,rfl⟩ := (SourceUnitaryLangDescentR6.specialEquiv F L d n lam hn hLang K hquad e).surjective g
  change toGU F K hquad n
    (SourceUnitaryLangDescentR6.specialEquiv F L d n lam hn hLang K hquad e
      (actionSourceSpecial F L d n lam sigma c hinv
        ((SourceUnitaryLangDescentR6.specialEquiv F L d n lam hn hLang K hquad e).symm
          (SourceUnitaryLangDescentR6.specialEquiv F L d n lam hn hLang K hquad e x)))) = _
  rw [MulEquiv.symm_apply_apply]
  change SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e
    (toSourceFixed F L d n lam (actionSourceSpecial F L d n lam sigma c hinv x)) =
      SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e
        (actionOnFixed F L d n lam sigma c hinv
          ((SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e).symm
            (SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e (toSourceFixed F L d n lam x))))
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem action_coordinate (g:fixedSubgroup (corrected F L d n lam)) :
    action F L d n lam hn hLang K hquad e sigma c hinv
      (SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e g)=
        SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e
          (actionOnFixed F L d n lam sigma c hinv g) := by
  change SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e
    (actionOnFixed F L d n lam sigma c hinv
      ((SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e).symm
        (SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e g))) = _
  rw [MulEquiv.symm_apply_apply]

theorem sourcePoint_action : action F L d n lam hn hLang K hquad e sigma c hinv
    (SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad e)=
      SourceUnitaryLangActionsR6.scalarPoint F L d n lam K hquad e
        (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang)
        (SourceUnitaryLangDescentR6.solution_equation F L d n lam hn hLang) c⁻¹*
          SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad e := by
  change action F L d n lam hn hLang K hquad e sigma c hinv
    (SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e
      (SourceUnitaryFixedSourcePointR6.sourcePoint F L d n lam)) = _
  rw [action_coordinate,SourceUnitaryFrobeniusInverseFieldR6.action_sourcePoint,map_mul]
  rfl

theorem action_mem (g:standardGU F K hquad n) :
    action F L d n lam hn hLang K hquad e sigma c hinv g∈subgroupL F L d n lam hn hLang K hquad e ↔
      g∈subgroupL F L d n lam hn hLang K hquad e := by
  apply image_automorphism_mem (SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e)
    (SourceUnitaryRationalSubgroupR6.sourceSubgroup F L d n lam (sourceWeights L (inverseFrobenius F L) d n lam))
    (actionOnFixed F L d n lam sigma c hinv)
  intro x
  exact ScalarLabelInverseFieldR6.preserves_centralizer L (inverseFrobenius F L) d n lam sigma c.val hinv L sigma x.val

theorem specialAction_mem (g:standardSU F K hquad n) :
    specialAction F L d n lam hn hLang K hquad e sigma c hinv g∈subgroupM F L d n lam hn hLang K hquad e ↔
      g∈subgroupM F L d n lam hn hLang K hquad e := by
  rw [subgroupM_eq_comap]
  change toGU F K hquad n (specialAction F L d n lam hn hLang K hquad e sigma c hinv g)∈
    subgroupL F L d n lam hn hLang K hquad e ↔toGU F K hquad n g∈subgroupL F L d n lam hn hLang K hquad e
  rw [specialAction_toGU]
  exact action_mem F L d n lam hn hLang K hquad e sigma c hinv _

variable (hfield : ∀x,weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelFieldCentralizerR6.unitAction L sigma x)=weight L (inverseFrobenius F L) d n lam x)

theorem field_mem (g:standardGU F K hquad n) :
    SourceUnitaryRationalGraphSubgroupR6.fieldAction F L d n lam hn hLang K hquad e sigma c hfield g∈
      subgroupL F L d n lam hn hLang K hquad e ↔g∈subgroupL F L d n lam hn hLang K hquad e := by
  apply image_automorphism_mem (SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e)
    (SourceUnitaryRationalSubgroupR6.sourceSubgroup F L d n lam (sourceWeights L (inverseFrobenius F L) d n lam))
    (SourceUnitaryFrobeniusFieldR6.fieldOnFixed F L d n lam sigma c hfield)
  intro x
  exact ScalarLabelOrbitSemilinearR6.coefficients_GL L (inverseFrobenius F L) d n lam
    (ScalarLabelFieldCentralizerR6.unitAction L sigma) c.val hfield L sigma x.val

theorem fieldSpecial_mem (g:standardSU F K hquad n) :
    SourceUnitaryRationalSpecialActionsR6.fieldSpecial F L d n lam hn hLang K hquad e sigma c hfield g∈
      subgroupM F L d n lam hn hLang K hquad e ↔g∈subgroupM F L d n lam hn hLang K hquad e := by
  rw [subgroupM_eq_comap]
  change toGU F K hquad n
    (SourceUnitaryRationalSpecialActionsR6.fieldSpecial F L d n lam hn hLang K hquad e sigma c hfield g)∈
      subgroupL F L d n lam hn hLang K hquad e ↔toGU F K hquad n g∈subgroupL F L d n lam hn hLang K hquad e
  rw [SourceUnitaryRationalSpecialActionsR6.fieldSpecial_toGU]
  exact field_mem F L d n lam hn hLang K hquad e sigma c hfield _

end Feit.SourceUnitaryRationalInverseFieldR6
